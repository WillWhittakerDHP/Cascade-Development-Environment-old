"""The card freeze (CE-40.3, deploy step 74): the gateway's tools, by name, over throwaway instances of the real
research service: production with its commissions in a store of their own and a bare repository standing in for the
private one, and a working edition with its commissions embedded. No live memory is touched.
    python3 CascadeServer/tests/freeze_test.py      (needs the gateway's requirements and PyYAML)

Checks: every card-write tool is refused by name and says where mathematics goes, previews included; reads, the atlas,
commissions, participants, handoffs, returns, declaration reviews and the lifecycle go on; the head is tagged and on the
private repository before anything is refused, and nothing is frozen if that fails; a write already running finishes
inside the freeze; a retry of a finished write gets its stored answer; a restart or a sync commits nothing; an
unreadable flag still freezes; lifting restores writes on the frozen head; and nothing in the store changes across.
"""
import asyncio
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="freeze-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
SVC = REPO / "CascadeServer/research/cascade_research_service.py"
PROD, ED = T / "prod", T / "edition"
SOCK, EDRUN = str(T / "run/r/research.sock"), str(T / "run/edition")
ED_SOCK = f"{EDRUN}-c-trial-1/research.sock"
BARE = T / "private.git"
subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(BARE)], check=True)
seed = subprocess.run(["git", "-C", str(BARE), "-c", "user.name=x", "-c", "user.email=x@x", "commit-tree", "-m", "base",
                       subprocess.run(["git", "-C", str(BARE), "mktree"], input="", capture_output=True, text=True).stdout.strip()],
                      capture_output=True, text=True, check=True).stdout.strip()
subprocess.run(["git", "-C", str(BARE), "update-ref", "refs/heads/main", seed], check=True)
fmt = T / "FORMAT.md"
fmt.write_text((REPO / "CascadeServer/research/FORMAT.md").read_text())
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:500]}]" if not cond and extra != "" else ""))


def start(root, sock, edition=None):
    env = {**{k: v for k, v in os.environ.items() if not k.startswith("CASCADE_")},
           "CASCADE_RESEARCH_ROOT": str(root), "CASCADE_RESEARCH_SOCKET": sock, "CASCADE_VERSIONS_JSON": str(vj),
           "CASCADE_RESEARCH_REMOTE": "" if edition else str(BARE), "CASCADE_RESEARCH_ORGANIZATION": "1",
           "CASCADE_RESEARCH_FORMAT": str(fmt),
           **({"CASCADE_RESEARCH_EDITION": edition} if edition else {"CASCADE_COMMISSIONS_ROOT": str(T / "commissions")})}
    Path(sock).parent.mkdir(parents=True, exist_ok=True)
    Path(sock).unlink(missing_ok=True)
    subprocess.run([sys.executable, "-I", "-B", str(SVC), "init"], env=env, check=True, stdout=subprocess.DEVNULL)
    p = subprocess.Popen([sys.executable, "-I", "-B", str(SVC)], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for _ in range(100):
        if Path(sock).exists():
            break
        time.sleep(0.1)
    return p


procs = {"prod": start(PROD, SOCK), "ed": start(ED, ED_SOCK, "c-trial-1")}
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(T / "snapshot"),
                  CASCADE_RESEARCH_ROOT=str(PROD), CASCADE_RESEARCH_SOCKET=SOCK, CASCADE_RESEARCH_EDITIONS_RUN=EDRUN,
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_SHAPE_LEADS="0")
(T / "gw").mkdir()
(T / "snapshot/CascadeServer/research").mkdir(parents=True)
(T / "snapshot/CascadeServer/research/cascade_research_service.py").write_bytes(SVC.read_bytes())
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C, research as R  # noqa: E402


class P:
    name, is_owner, scopes = "test", False, {"memory", "research", "bank", "library"}


A.me = lambda: P()
C.require = lambda principal, scope: None          # scopes are not under test here


def tool(name, /, **kw):
    """One of the gateway's tools, by its own name; a refusal comes back as {"error": ...}."""
    async def go():
        R._EDITION_COMS["at"] = 0.0
        try:
            return await getattr(A, name)(**kw)
        except Exception as e:  # noqa: BLE001
            return {"error": f"{type(e).__name__}: {e}"}
    return asyncio.run(go())


def raw(path, body=None, sock=SOCK, who="test"):
    return asyncio.run(R._request("POST", path, dict(body or {}, principal=who), sock=sock))[1]


def freeze(on, sock=SOCK, **kw):
    return raw("/cards/freeze", dict({"on": on, "corpus": "c" * 40}, **kw), sock, "cutover:test")


def git(*a, repo=PROD / "repo"):
    return subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True).stdout.strip()


def store(repo=PROD / "repo"):
    """The card repository as it stands: head, its branch and remote branch, the index, and every file's bytes."""
    files = hashlib.sha256()
    for p in sorted(repo.rglob("*")):
        if p.is_file() and ".git" not in p.relative_to(repo).parts:
            files.update(str(p.relative_to(repo)).encode() + b"\0" + p.read_bytes())
    return git("rev-parse", "HEAD", repo=repo), git("status", "--porcelain", repo=repo), files.hexdigest()


FROZE = "the cards are frozen"
try:
    # ------------------------------------------------------------------------------ before: open, and inert
    ok("error" not in tool("commission_open", commission="CE-90", text="# Work"), "a commission opens")
    B = {"commission": "CE-90", "participant_id": "lead"}
    q = tool("research_record", kind="question", title="A question", claim="Is it so?", concepts=["alpha"], request_id="write-q-0001", **B)
    f = tool("research_record", kind="note", title="A note", claim="It is so.", concepts=["alpha"], request_id="write-f-0001", **B)
    batch = dict(records=[{"kind": "note", "title": "In a batch", "claim": "One."}], dry_run=False, request_id="write-b-0001", **B)
    b = tool("research_record_batch", **batch)
    tool("research_record", kind="note", title="Another", claim="Elsewhere.", concepts=["gamma"], **B)
    ok(q.get("id") and f.get("id") and b.get("committed"), "cards are written while writes are open", (q, f, b))
    ok(tool("research_status").get("cards_frozen", "absent") is None, "the status says the cards are not frozen")
    r = freeze(False)
    ok(r["ok"] and r["lifted"] is None and store()[0] == r["head"], "lifting when nothing is frozen does nothing", r)
    ok(not raw("/cards/freeze", {"on": True})["ok"] and not (PROD / "cards-frozen").exists(),
       "an ordinary caller cannot freeze the cards")

    # ------------------------------------------------------------------------------ all or nothing
    BARE.rename(T / "away.git")
    r = freeze(True)
    ok(not r["ok"] and "nothing was frozen" in r["error"] and not (PROD / "cards-frozen").exists(),
       "with the private repository unreachable, nothing is frozen", r)
    ok("error" not in tool("research_maintain", id=f["id"], reason="still open", concepts=["alpha", "beta"], **B),
       "and writes stay open")
    (T / "away.git").rename(BARE)

    # ------------------------------------------------------------------------------ freeze, with writes in flight
    out = {}
    ts = [threading.Thread(target=lambda i=i: out.__setitem__(i, raw("/create", {
        "kind": "note", "title": f"In flight {i}", "claim": f"Claim {i}.", "request_id": f"in-flight-{i:04d}"}))) for i in range(8)]
    for t in ts[:4]:
        t.start()
    fz = freeze(True)
    for t in ts[4:]:
        t.start()
    for t in ts:
        t.join()
    ok(fz["ok"] and not fz["already"], "the cards are frozen", fz)
    tag = fz["frozen"]["tag"]
    written = [r["id"] for r in out.values() if r["ok"]]
    listed = git("ls-tree", "-r", "--name-only", tag)
    ok(all(r["ok"] or FROZE in r["error"] for r in out.values()) and all(i in listed for i in written)
       and all(not out[i]["ok"] for i in range(4, 8)),
       "a write in flight either finished inside the frozen head or was refused", out)
    before = store()
    ok(before[0] == fz["frozen"]["head"] and before[1] == "", "the frozen head is the head, with a clean tree", before)
    ok(git("rev-parse", f"{tag}^{{commit}}", repo=BARE) == before[0] == git("rev-parse", "research-memory", repo=BARE)
       and tag == f"cards-frozen-{before[0][:12]}", "the private repository has the head and the tag naming it", tag)
    again = freeze(True)
    ok(again["ok"] and again["already"] and again["frozen"] == fz["frozen"], "freezing again changes nothing", again)
    subprocess.run(["git", "-C", str(BARE), "tag", "-d", tag], check=True, stdout=subprocess.DEVNULL)
    ok(freeze(True)["ok"] and git("rev-parse", f"{tag}^{{commit}}", repo=BARE) == before[0], "and puts back a tag missing from the private repository")

    made = git("rev-parse", tag)
    freeze(False); git("tag", "-d", tag)
    r = freeze(True)
    ok(r["ok"] and r["frozen"]["tag"] == tag and git("rev-parse", tag) == made, "a store without the tag takes the private repository's", r)
    for x in PROD.glob("cards-frozen.lifted.*"):
        x.unlink()
    fz = r

    # ------------------------------------------------------------------------------ each write tool, by name
    new = {"kind": "note", "title": "New", "claim": "New."}
    writes = {
        "research_record": dict(new, **B),
        "research_record_batch": dict(records=[new], dry_run=False, request_id="frozen-b-0001", **B),
        "research_relate": dict(id=f["id"], relation="relates", target=q["id"], **B),
        "research_maintain": dict(id=f["id"], reason="x", concepts=["gamma"], **B),
        "research_revise": dict(id=f["id"], reason="x", claim="Changed.", **B),
        "research_review": dict(id=f["id"], verdict="stands", text="Checked.", **B),
        "research_settle": dict(id=q["id"], state="settled", reason="x", settled_by=f["id"], **B),
        "research_rekey": dict(dry_run=False, expected_head=before[0], request_id="frozen-k-0001", **B)}
    for name, kw in writes.items():
        r = tool(name, **kw)
        ok(FROZE in r.get("error", "") and "nothing was written" in r["error"] and "workspace_publish" in r["error"]
           and "return_file" in r["error"], f"frozen: {name} is refused and says where mathematics goes", r)
    ok("review_declaration" in tool("research_review", **writes["research_review"])["error"], "a refused review names review_declaration")
    ok(FROZE in tool("research_record_batch", records=[new], **B).get("error", "") and FROZE in tool("research_rekey", **B).get("error", ""),
       "previews are refused too: nothing could follow them")
    ok(FROZE in tool("research_maintain", id=f["id"], reason="x", delete="redundant", **B).get("error", ""), "a deletion is refused")
    spec_routes = json.loads(subprocess.run([sys.executable, "-I", "-c", (
        "import importlib.util,json,sys;s=importlib.util.spec_from_file_location('s',sys.argv[1]);"
        "m=importlib.util.module_from_spec(s);s.loader.exec_module(m);print(json.dumps(sorted(m.CARD_WRITES)))"), str(SVC)],
        capture_output=True, text=True).stdout)
    ok(all(FROZE in raw(p, {"id": f["id"]}).get("error", "") for p in spec_routes) and len(spec_routes) == len(writes),
       "every card-write route of the service itself refuses", spec_routes)

    # retries
    r = tool("research_record", kind="note", title="A note", claim="It is so.", concepts=["alpha"], request_id="write-f-0001", **B)
    ok(r.get("id") == f["id"] and r.get("replayed"), "a retry of a write finished before the freeze gets its stored answer", r)
    r = tool("research_record_batch", **batch)
    ok("error" not in r and r.get("ids") == b.get("ids"), "so does a batch", r)
    j = PROD / "requests/write-half-01.json"
    j.write_text(json.dumps({"stage": "accepted", "request_id": "write-half-01"}))
    r = tool("research_record", request_id="write-half-01", **dict(new, **B))
    ok(FROZE in r.get("error", "") and "never finished" in r["error"], "a retry of one that never finished says so", r)
    j.unlink()
    ok(store() == before, "no refused or replayed write changed the store")

    # ------------------------------------------------------------------------------ everything else goes on
    for name, kw in {"research_get": dict(id=f["id"]), "research_on": dict(concept="alpha"), "research_search": dict(query="note"),
                     "research_history": dict(id=f["id"]), "research_between": dict(a="alpha", b="gamma"),
                     "research_partners": dict(seed="alpha"), "research_changes": dict(focus="alpha"),
                     "research_view": dict(name="unlinked"), "research_schema": {}, "research_validate": {},
                     "research_log": dict(commission="CE-90"), "research_status": {}}.items():
        r = tool(name, **kw)
        ok("error" not in r, f"frozen: {name} still reads", r)
    ok((tool("research_status").get("cards_frozen") or {}).get("head") == before[0], "the status shows the freeze and its head")
    ok("refused" in tool("research_schema").get("frozen", ""), "the schema opens by saying that card writes are refused")
    ok(raw("/atlas/edition").get("schema") == "cascade.atlas-edition/1", "frozen: the atlas edition is built and served")
    p = tool("participant_issue", commission="CE-90", role="critic", purpose="check")
    ok(p.get("participant_id"), "frozen: a participant is issued", p)
    r = tool("return_file", commission="CE-90", participant_id=p.get("participant_id"), report_request_id="critic-00001", text="Found it.")
    ok(r.get("return_id"), "frozen: a return is filed", r)
    r = tool("return_mark", commission="CE-90", return_ids=[r.get("return_id")], by_commission="CE-90", participant_id="lead")
    ok("error" not in r, "frozen: a return is marked read", r)
    r = tool("handoff_post", text="# Handoff", **B)
    ok("error" not in r, "frozen: a handoff is posted", r)
    r = raw("/decl/review", {"declarations": [{"name": "Cascade.Support", "statement": "a" * 64, "closure": "b" * 64}],
                             "verdict": "stands", "text": "Read it.", "request_id": "decl-review-01", **B})
    ok(r.get("review_id"), "frozen: a declaration's review is filed", r)
    ok("error" not in tool("commission_open", commission="CE-91", text="# Next", continues="CE-90"), "frozen: a successor commission opens")
    r = tool("commission_stop", commission="CE-90", reason="done")
    ok("error" not in r, "frozen: a commission stops", r)
    ok("error" not in tool("commission_status", commission="CE-90", include_text=True), "frozen: a commission reads")
    ok(store() == before, "none of that touched the card repository")

    # ------------------------------------------------------------------------------ restart, sync, another push
    fmt.write_text(fmt.read_text() + "\nA later deploy's text.\n")
    procs["prod"].terminate(); procs["prod"].wait()
    procs["prod"] = start(PROD, SOCK)
    ok(store() == before, "a deploy that changes FORMAT.md and restarts the service commits nothing")
    other = T / "other"
    subprocess.run(["git", "clone", "-q", "-b", "research-memory", str(BARE), str(other)], check=True)
    subprocess.run(["git", "-C", str(other), "-c", "user.name=x", "-c", "user.email=x@x", "commit", "-q", "--allow-empty", "-m", "elsewhere"], check=True)
    subprocess.run(["git", "-C", str(other), "push", "-q"], check=True)
    r = raw("/sync")
    ok(store() == before and r["pushed"] is False, "a sync never moves the frozen head, and says the private branch differs", r)
    subprocess.run(["git", "-C", str(BARE), "update-ref", "refs/heads/research-memory", before[0]], check=True)
    ok(raw("/sync")["pushed"] is True and store() == before, "and succeeds once it does not")
    flag = (PROD / "cards-frozen").read_text()
    (PROD / "cards-frozen").write_text("{half")
    ok(FROZE in tool("research_record", **dict(new, commission="CE-91", participant_id="lead")).get("error", ""), "a flag that cannot be read still freezes")
    (PROD / "cards-frozen").write_text(flag)

    # ------------------------------------------------------------------------------ the working edition
    ok("error" not in tool("commission_open", commission="CT-01", text="# Trial", store="edition:c-trial-1"), "a trial opens in the edition")
    BT = {"commission": "CT-01", "participant_id": "lead"}
    ok(tool("research_record", **new, **BT).get("store") == "edition:c-trial-1", "the edition is its own store: production's freeze is not its freeze")
    r = freeze(True, ED_SOCK)
    ok(r["ok"] and r["frozen"]["tag"] is None, "the edition freezes, without a tag", r)
    cards = lambda: git("rev-parse", "HEAD:research/records", repo=ED / "repo")  # noqa: E731
    c0 = cards()
    ok(FROZE in tool("research_record", **new, **BT).get("error", ""), "a card write to the edition is refused")
    r = tool("participant_issue", commission="CT-01", role="critic", purpose="check")
    ok("error" not in r and cards() == c0 and freeze(True, ED_SOCK)["already"], "its commissions, kept in the same repository, go on", r)

    # ------------------------------------------------------------------------------ reversal
    r = freeze(False)
    ok(r["ok"] and r["head_unchanged"] and r["lifted"]["corpus"] == "c" * 40 and store() == before
       and len(list(PROD.glob("cards-frozen.lifted.*"))) == 1,
       "lifting changes nothing in the store and gives back the corpus revision of the freeze", r)
    ok(git("rev-parse", f"{tag}^{{commit}}", repo=BARE) == before[0], "the tag stays")
    B = {"commission": "CE-91", "participant_id": "lead"}
    r = tool("research_record", **new, **B)
    ok(r.get("id") and git("rev-parse", "HEAD~1") == before[0], "writes go on from the frozen head", (r, git("log", "--oneline", "-4")))
    for name, kw in {"research_relate": dict(id=f["id"], relation="relates", target=q["id"]),
                     "research_revise": dict(id=f["id"], reason="x", claim="Changed."),
                     "research_review": dict(id=q["id"], verdict="stands", text="Checked."),
                     "research_settle": dict(id=q["id"], state="settled", reason="x", settled_by=f["id"]),
                     "research_record_batch": dict(records=[dict(new, title="After")], dry_run=False, request_id="after-b-0001"),
                     "research_rekey": {}, "research_maintain": dict(id=f["id"], reason="x", concepts=["delta"])}.items():
        r = tool(name, **kw, **B)
        ok("error" not in r, f"lifted: {name} writes again", r)
    ok(freeze(False, ED_SOCK)["ok"] and "error" not in tool("research_record", **new, **BT), "and in the edition")
    r = freeze(True)
    ok(r["ok"] and not r["already"] and r["frozen"]["tag"] != tag, "a second freeze takes the new head under its own tag", r)
    freeze(False)

    # ------------------------------------------------------------------------------ deploy step 74 itself
    # Run as written, with its server paths moved here, `sudo -u cascade-gw` running the command directly and the
    # backup a stand-in that records its runs, over a small repository standing in for the deployed checkout.
    src, dep, logd = T / "src", T / "src/CascadeServer/deploy", T / "log"
    (dep / "files").mkdir(parents=True); logd.mkdir(); (T / "backup").mkdir(); (src / "CascadeMemory").mkdir()
    for n, body in (("sudo", 'shift 2; exec "$@"'), ("cascade-backup", f'[ ! -e {T}/no-backup ] || exit 1; echo run >> {T}/backup/runs')):
        (T / n).write_text(f"#!/bin/bash\n{body}\n"); (T / n).chmod(0o755)
    real = (REPO / "CascadeServer/deploy/74-card-freeze.sh").read_text()
    for a, b_ in (("/run/cascade-research/research.sock", SOCK), ("/run/cascade-research-edition", EDRUN), ("/usr/local/sbin/cascade-backup", f"{T}/cascade-backup"),
                  ("/var/lib/cascade-backup", f"{T}/backup"), ("/var/log/cascade", str(logd)), ("need_root", ":")):
        ok(a in real, f"step 74 names {a}")
        real = real.replace(a, b_)
    (dep / "74-card-freeze.sh").write_text(real)
    (dep / "lib.sh").write_text((REPO / "CascadeServer/deploy/lib.sh").read_text().replace("/etc/cascade/server.env", f"{T}/none"))
    (T / "editions").mkdir(); (T / "editions/c-trial-1").symlink_to(ED)
    sg = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=x", "-c", "user.email=x@x", *a], check=True, capture_output=True)  # noqa: E731
    sg("init", "-q")

    def deploy(state, corpus=None):
        (dep / "files/cards.state").write_text(f"# x\ncards={state}\n")
        (src / "CascadeMemory/A.lean").write_text(corpus or "a")
        sg("add", "-A"); sg("commit", "-q", "--allow-empty", "-m", f"deploy {state}")
        r = subprocess.run(["bash", str(dep / "74-card-freeze.sh")], capture_output=True, text=True, env={
            **os.environ, "PATH": f"{T}:{os.environ['PATH']}", "CASCADE_MEMORY_ROOT": str(PROD), "CASCADE_EDITIONS_ROOT": str(T / "editions")})
        return r.returncode, r.stdout + r.stderr
    flags = lambda: ((PROD / "cards-frozen").exists(), (ED / "cards-frozen").exists())  # noqa: E731
    runs = lambda: len((T / "backup/runs").read_text().split()) if (T / "backup/runs").exists() else 0  # noqa: E731
    h = store()
    c, o = deploy("open")
    ok(c == 0 and flags() == (False, False) and runs() == 0 and store() == h, "step 74 with cards=open on open cards does nothing", o)
    (T / "no-backup").touch()
    c, o = deploy("frozen")
    ok(c != 0 and flags() == (True, True) and "run this step again" in o, "cards=frozen freezes production and the edition; a failed backup fails the step", o)
    (T / "no-backup").unlink()
    c, o = deploy("frozen")
    ok(c == 0 and runs() == 1 and "already frozen" in o, "run again, it seals the backup it owed", o)
    c, o = deploy("frozen")
    ok(c == 0 and runs() == 1 and store() == h, "and once more, nothing", o)
    c, o = deploy("nonsense")
    ok(c != 0 and flags() == (True, True), "an unknown state fails and changes nothing", o)
    deploy("frozen", "b")
    c, o = deploy("open", "c")
    lst = "".join(p.read_text() for p in logd.glob("corpus-since-freeze-*"))
    ok(c == 0 and flags() == (False, False) and store() == h and "M\tCascadeMemory/A.lean" in lst and "corpus changes since the freeze" in o,
       "cards=open lifts both and lists what the corpus gained since the freeze", (o, lst))
finally:
    for p in procs.values():
        p.terminate()
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
