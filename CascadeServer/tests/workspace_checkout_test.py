"""Real Git checkouts against a disposable origin. Only host allocation is simulated."""
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, inspect as I


def refused(call, message):
    try:
        call()
    except C.GatewayError as exc:
        assert message in str(exc), str(exc)
    else:
        raise AssertionError("expected refusal: " + message)


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.STATE, C.WS_ROOT, C.MOUNTS = root / "gateway", root / "ws", root / "pins"
    for path in (C.STATE, C.WS_ROOT, C.MOUNTS):
        path.mkdir()
    src = root / "origin"
    src.mkdir()

    def git(*args):
        return subprocess.check_output(["git", "-C", str(src), *args], text=True).strip()

    git("init", "-qb", "main")
    git("config", "user.name", "Fixture")
    git("config", "user.email", "fixture@example.invalid")
    rel = "COMMISSIONS/B3-A08/organized/Probe.lean"
    file = src / rel
    file.parent.mkdir(parents=True)
    file.write_text("theorem original : True := trivial\n")
    git("add", ".")
    git("commit", "-qm", "first")
    pin = git("rev-parse", "HEAD")
    file.write_text("theorem later : True := trivial\n")
    git("commit", "-qam", "second")
    C.REPO_URL, C.MIRROR, C.REPO_SNAPSHOT = str(src), src / ".git", root / "absent"
    host = root / "host.sh"
    host.write_text('set -eu\ncase "$1" in\nws-create*) mkdir -p "$WS/$2/repo";;\nws-retire) mv "$WS/$2" "$WS/retired-$2";;\nesac\n'.replace("$WS", str(C.WS_ROOT)))
    C.JOB_CMD = ["sh", str(host)]
    name = "a08-historical-workspace-test01"
    assert len(name) == 31
    who = C.Principal("t", "fixture", ["lean"])
    ident = {"status": "verified-build", "release": "fixture", "build_id": "local", "toolchain": {"elan": "local"}}

    def create(base, branch=None):
        return C.create_ws(who, name, base=base, branch=branch, build="fixture")

    for invalid in (name + "x", "upperCase", "/invalid", "bad\n"):
        refused(lambda: C.check_ws_id(invalid), "workspace id")
    with patch.object(C, "RESEARCH_SLOT", None), patch.object(C, "foundation_identity", return_value=ident):
        refused(lambda: create("missing"), "base:")
        C.ENGINEERING.set(True)
        refused(lambda: create("missing"), "fetch failed")
        C.ENGINEERING.set(False)
        assert not C.ws_gitdir(name).exists() and not (C.WS_ROOT / name).exists()
        # A failed checkout after allocation must release the label for the same caller.
        with patch.object(C, "atomic_json", side_effect=RuntimeError("simulated storage error")):
            try:
                create(pin)
            except RuntimeError as exc:
                assert str(exc) == "simulated storage error"
            else:
                raise AssertionError("metadata write unexpectedly succeeded")
        assert not C.ws_gitdir(name).exists() and not (C.WS_ROOT / name).exists()
        C.ENGINEERING.set(True)
        m = create("exp:" + pin)
        assert m["head_at_creation"] == pin and C.read_file(name, rel) == "theorem original : True := trivial\n"
        refused(lambda: create(pin), "already exists")
        # The original remote pin is available independently of the shared mirror or a live checkout.
        C.MIRROR = root / "missing-mirror"
        (C.WS_ROOT / ("retired-" + name)).rename(root / "first-failure")
        C.retire_ws(who, name)
        assert I.source_list(source="exp:" + pin)["files"] == [rel]
        assert I.source_read(rel, source="exp:" + pin)["text"].startswith("theorem original")
        C.ENGINEERING.set(False)
        refused(lambda: create(pin), "already exists")
    print("PASS exact commit, failed allocation retry, checkout rollback, 31-character label and source access after retirement")

    # Installed gateway policy. Repeated requests preserve dirty work, while
    # test slots archive their whole checkout before returning to the pool.
    with patch.object(C, "RESEARCH_SLOT", "cascade-research"), patch.object(C, "foundation_identity", return_value=ident):
        old = name
        C.MIRROR = src / ".git"
        name = C.RESEARCH_SLOT
        m = create(pin)
        assert not (C.WS_ROOT / name / "repo" / rel).exists(), "an investigator's checkout of an earlier commit of main leaves past work out"
        draft = C.WS_ROOT / name / "repo" / "draft"
        draft.write_text("unpublished")
        resumed = create(pin)
        assert resumed["reused"] and resumed["created_at"] == m["created_at"]
        refused(lambda: create("main"), "different checkout")
        refused(lambda: create(pin, "lab/other"), "branch:")
        refused(lambda: C.retire_ws(who, name), "is not retired")
        refused(lambda: C.create_ws(who, "another"), "use a research workspace")
        refused(lambda: C.create_ws(who, "e2e-pool-a"), "reserved")
        refused(lambda: C.check_slot(who, "probe-random", "release", True), "cascade-probe")
        C.check_slot(who, "cascade-probe", "release", True)
        C.check_slot(who, "candidate-work", "release")
        tester = C.Principal("test", "e2e-test", ["lean"])
        refused(lambda: C.create_ws(tester, "e2e-a-123"), "fixed e2e")
        slot = "e2e-pool-a"
        for i in range(2):
            C.create_ws(tester, slot, base=pin, build="fixture")
            scratch = C.WS_ROOT / slot / "repo" / "scratch-test"
            assert not scratch.exists()
            scratch.write_text(str(i))
            refused(lambda: C.retire_ws(who, slot), "reserved")
            with patch.object(C.ADMISSION, "waiting", [C.ADMISSION.ticket(slot, "lean")]):
                refused(lambda: C.retire_ws(tester, slot), "queued work")
            C.retire_ws(tester, slot)
            (C.WS_ROOT / ("retired-" + slot)).rename(root / f"old-{i}")
            assert (root / f"old-{i}/repo/scratch-test").read_text() == str(i)
        archives = list((C.STATE / "test-history" / slot).iterdir())
        assert len(archives) == 2 and all((a / "repo.git/HEAD").exists() and
                                          (a / "workspace.json").exists() for a in archives)
        assert draft.read_text() == "unpublished" and C.ws_meta_path(old).exists()
        C.MIRROR = src / ".git"

        plain = C.git
        C.git = lambda w, *a, **k: plain(w, *(("-c", "protocol.file.allow=always", *a) if a[0] == "fetch" else a), **k)

        # A workspace is one tree: no commit before its base, no other branch, no tag. It is one commission's.
        for n in range(3):
            (src / "Later.lean").write_text(f"def later := {n}\n")
            git("add", "."); git("commit", "-qm", f"PLANTED-MESSAGE-{n}")
        for d in ("COMMISSIONS/B001", "RESEARCH/records", "sources/N"):
            (src / d).mkdir(parents=True, exist_ok=True)
            (src / d / "README.md").write_text("PLANTED-PROSE\n"); (src / d / "A.lean").write_text("def a := 1\n")
        git("add", "."); git("commit", "-qm", "prose")
        git("tag", "old-tag", pin)
        git("branch", "lab/b002-other"); tip = git("rev-parse", "main")
        one, two = {"commission": "B001", "participant_id": "lead"}, {"commission": "B002", "participant_id": "lead"}

        def make(ws, bound, **kw):
            return C.create_ws(who, ws, build="fixture", bound=bound, **kw)

        def store(ws):
            log = C.git(ws, "log", "--all", "--format=%H %s").split("\n")[:-1]
            blobs = C.git(ws, "cat-file", "--batch-all-objects", "--batch-check").splitlines()
            return [x[:40] for x in log], [b for b in blobs if " commit " in b], C.git(ws, "for-each-ref", "--format=%(refname)").split()

        a = make("cascade-research-2", one)
        assert a["branch"] == "lab/b001-2" and a["head_at_creation"] == tip, a
        log, commits, refs = store("cascade-research-2")
        assert log == [tip] and len(commits) == 1 and set(refs) == {"refs/heads/lab/b001-2", "refs/remotes/origin/main"}, (log, commits, refs)
        assert C.main_base("cascade-research-2", tip) == tip
        tree = C.WS_ROOT / "cascade-research-2/repo"
        assert not list(tree.rglob("README.md")) and (tree / "RESEARCH/records/A.lean").exists(), "prose of past work is left out"
        assert not C.git("cascade-research-2", "status", "--porcelain").strip()
        refused(lambda: make("cascade-research-3", one, branch="lab/b002-other"), "branch:")
        refused(lambda: make("cascade-research-3", one, base="lab/b002-other"), "base:")
        assert make("cascade-research-2", one)["reused"]
        # Another commission takes it only once it is idle and its work is published, and gets a fresh tree.
        refused(lambda: make("cascade-research-2", two), "used by other work")
        with patch.object(C, "HAND_ON_IDLE_SECS", 0):
            mine = C.WS_ROOT / "cascade-research-2" / "repo" / "Mine.lean"
            mine.write_text("theorem planted_by_b001 : True := trivial\n")
            refused(lambda: make("cascade-research-2", two), "not published")
            C.publish(who, "cascade-research-2", push=False, bound=dict(one, role="lead"))
            refused(lambda: make("cascade-research-2", two), "not published")
            C.git("cascade-research-2", "update-ref", C.upstream_ref("lab/b001-2"), "HEAD")
            C.git("cascade-research-2", "-c", "protocol.file.allow=always", "push", "-q", "origin", "HEAD:refs/heads/lab/b001-2")
            b = make("cascade-research-2", two)
            assert b["commission"] == "B002" and b["branch"] == "lab/b002-2" and not mine.exists(), b
            assert store("cascade-research-2")[0] == [tip] and "planted" not in C.git("cascade-research-2", "log", "--all", "-p")
            assert len(list((C.STATE / "handed-on/cascade-research-2").iterdir())) == 1
            # Its own branch resumes, with its own commits and what they start from.
            again = make("cascade-research-3", one, branch="lab/b001-2")
            log = store("cascade-research-3")[0]
            assert (C.WS_ROOT / "cascade-research-3/repo/Mine.lean").exists() and len(log) == 2 and tip in log, log
            assert again["head_at_creation"] != tip and C.main_base("cascade-research-3", again["head_at_creation"]) == tip
            # and still publishes: a store without the past pushes to one that has it
            (C.WS_ROOT / "cascade-research-3/repo/More.lean").write_text("def more := 1\n")
            C.publish(who, "cascade-research-3", push=False, bound=dict(one, role="lead"))
            C.git("cascade-research-3", "-c", "protocol.file.allow=always", "push", "-q", "origin", "HEAD:refs/heads/lab/b001-2")
            assert git("log", "--format=%s", "-1", "lab/b001-2") == "Add More.lean"
            assert "PLANTED-PROSE" in git("show", "lab/b001-2:sources/N/README.md"), "a commit does not delete what was left out"
        C.git = plain
        print("PASS one tree per workspace, own branches only, handed on fresh, resumed with its own commits alone")
        print("PASS persistent research, isolated test reuse, archive preservation and busy refusal")
