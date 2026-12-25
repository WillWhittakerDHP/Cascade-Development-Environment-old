"""Workspaces of every kind, on a main that gets a new root: new_root.py, then status, plan, renew, publish and backup.
    python3 CascadeServer/tests/new_root_test.py
Real Git on bare repositories that stand for GitHub, and the server's mirror. The gateway's own functions do the rest.
"""
import asyncio
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "CascadeServer/deploy/new_root.py"
T = Path(tempfile.mkdtemp(prefix="new-root-test-"))
STATE, HUB = T / "state/gateway", T / "github/Cascade-Development-Environment.git"
ENV = {"CASCADE_ROOT": str(T), "CASCADE_GW_STATE": str(STATE), "CASCADE_REPO_SNAPSHOT": str(T / "absent"), "CASCADE_REPO_URL": str(HUB)[:-4],
       "CASCADE_UNIT_ACTIVE": str(T / "active"), "CASCADE_CORPUS_DIR": str(T / "corpus"), "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null",
       "CASCADE_GATEWAY_CODE": str(REPO / "CascadeServer/gateway"), "PYTHONDONTWRITEBYTECODE": "1"}
os.environ.update(ENV)
(STATE / "workspaces").mkdir(parents=True); (STATE / "secrets").mkdir(); (STATE / "secrets/github-deploy-key").write_text("")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import core as C, release as RL  # noqa: E402

failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:1500]}"), flush=True)


def g(where, *a, **kw):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-C", str(where), *a], check=True, capture_output=True, text=True, **kw).stdout.strip()


def put(root, files):
    for p, t in files.items():
        (root / p).parent.mkdir(parents=True, exist_ok=True)
        (root / p).write_text(t)


def commit(root, files, what="x"):
    put(root, files)
    g(root, "add", "-A", "--sparse"); g(root, "commit", "-qm", what)
    return g(root, "rev-parse", "HEAD")


def said(fn, *a, **kw):
    try:
        return fn(*a, **kw)
    except C.GatewayError as e:
        return f"refused: {e}"


# the former main: three commits, a branch of its own for the Atlas page
src = T / "src"
subprocess.run(["git", "init", "-qb", "main", str(src)], check=True)
BODY = "".join(f"line {i}\n" for i in range(20))
served = {"ci/tree.json": '{"served": true}\n'}
first = commit(src, {**served, "A.lean": BODY, "B.lean": "b\n", "Gone.lean": "gone\n", "RESEARCH/past.md": "past\n", "RESEARCH/P.lean": "p\n"})
second = commit(src, {"A.lean": BODY.replace("line 1\n", "line one\n")})
g(src, "branch", "atlas")
g(src, "rm", "-q", "Gone.lean")
tip = commit(src, {"A.lean": BODY.replace("line 1\n", "line one\n").replace("line 18\n", "line eighteen\n"), "B.lean": "b of a branch\n", "C.lean": "c\n"})
tip = commit(src, {"B.lean": "b of main\n"})
g(src, "checkout", "-q", "atlas"); page = commit(src, {"ATLAS/index.html": "<html>1</html>\n"}); g(src, "checkout", "-q", "main")
HUB.parent.mkdir(); subprocess.run(["git", "clone", "-q", "--mirror", str(src), str(HUB)], check=True)
C.MIRROR.parent.mkdir(parents=True); subprocess.run(["git", "clone", "-q", "--mirror", str(HUB), str(C.MIRROR)], check=True)
active = T / "active"; active.write_text("#!/bin/sh\n[ \"$1\" = cascade-job-j1.service ]\n"); active.chmod(0o755)
C.atomic_json(STATE / "jobs-active.json", {"jobs": [{"job": "j1", "workspace": "busy", "state": "running"}]})


def workspace(ws, at, kind="research", depth=1, **meta):
    repo, gd = T / "workspaces" / ws / "repo", C.ws_gitdir(ws)
    repo.mkdir(parents=True); gd.parent.mkdir(parents=True, exist_ok=True)
    ref = "atlas" if meta.get("base") == "atlas" else "main"
    subprocess.run(["git", "init", "-q", f"--separate-git-dir={gd}", str(repo)], check=True)
    g(repo, "remote", "add", "origin", str(HUB)[:-4])
    g(repo, "fetch", "-q", f"--depth={depth}", "--no-tags", HUB.as_uri(), at)
    g(repo, "update-ref", f"refs/remotes/origin/{ref}", at)
    C.leave_out_prose(ws)
    g(repo, "checkout", "-qB", f"lab/{ws}", at)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "kind": kind, "branch": f"lab/{ws}", "base": "main", "build_id": "b", "head_at_creation": at, "commission": "CE-90", **meta})
    return repo


g(HUB, "config", "uploadpack.allowAnySHA1InWant", "true")
clean = workspace("clean", tip)
sent = workspace("sent", first)                       # its change reached main in another commit, and main went on
commit(sent, {"A.lean": BODY.replace("line 1\n", "line one\n")}); put(sent, {"B.lean": "b of a branch\n"})
edited = workspace("edited", first)
put(edited, {"A.lean": BODY.replace("line 9\n", "line nine\n"), "New.lean": "new\n", "RESEARCH/note.md": "an untracked note\n", "B.lean": "b of mine\n"})
(edited / "RESEARCH/P.lean").unlink()
ahead = workspace("ahead", first)
gone = commit(ahead, {"Held.lean": "amended away\n"}); g(ahead, "reset", "-q", "--hard", "HEAD^")
one = commit(ahead, {"Mine.lean": "1\n"}, "one\n\nCascade-Lab-Workspace: ahead"); two = commit(ahead, {"Mine.lean": "2\n", "A.lean": BODY.replace("line 9\n", "line nine\n")}, "two")
SAID = "--format=%an %ae %at %cn %ct %B"
were = g(ahead, "log", "-2", SAID)
put(ahead, {"Mine.lean": "3\n"})
published = workspace("published", second)
commit(published, {"Sent.lean": "sent\n"})
who, bound = C.Principal("t", "tester", ["lean", "release"]), {"commission": "CE-90", "participant_id": "lead", "role": "lead"}
r = said(C.publish, who, "published", bound=bound)
ok(r["push"]["pushed"], "before: a branch is published", r)
busy = workspace("busy", first)
stranger = workspace("stranger", first, commission="B3-A01")
put(stranger, {"Work.lean": "hours of it\n"})
retired = workspace("old", first); commit(retired, {"Retired.lean": "r\n"})
C._mark("old", retired_at="2026-01-01T00:00:00Z")
(T / "workspaces/.retired").mkdir(); (T / "workspaces/old").rename(T / "workspaces/.retired/old-20260101T000000Z")
draft = workspace("draft", page, base="atlas"); put(draft, {"ATLAS/index.html": "<html>2</html>\n"})
release = workspace("rel", tip, kind="release", depth=100)
C.HELD.mkdir(exist_ok=True)

# the new root: the same files, one commit, and the page's branch another
SAME = {"GIT_AUTHOR_DATE": "2026-01-02T00:00:00Z", "GIT_COMMITTER_DATE": "2026-01-02T00:00:00Z"}
new = g(src, "commit-tree", f"{tip}^{{tree}}", "-m", "Cascade", env={**os.environ, **SAME})
newpage = g(src, "commit-tree", f"{page}^{{tree}}", "-m", "Atlas", env={**os.environ, **SAME})


def cross():
    p = subprocess.run([sys.executable, str(SCRIPT), tip], env={**os.environ, **ENV}, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


r = cross()
ok(r == (0, "") and not (STATE / "new-root.json").exists(), "while main keeps its history there is nothing to do", r)
HUB.rename(T / "github/former.git")
subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(HUB)], check=True)
g(src, "push", "-q", str(HUB), f"{new}:refs/heads/main", f"{newpage}:refs/heads/atlas")
g(C.MIRROR, "config", "gc.auto", "0"); g(C.MIRROR, "fetch", "-q", "--prune", "origin")

r = said(C.renew, "stranger", C.get_ws("stranger"))
ok("nothing was changed" in str(r) and (stranger / "Work.lean").read_text() == "hours of it\n" and g(stranger, "rev-parse", "HEAD") == first,
   "a workspace whose base is not on main is not renewed, and keeps its work", r)
for ws in ("ahead", "published"):
    r = said(C.push_branch, ws, f"lab/{ws}")
    ok(isinstance(r, str) or not r["pushed"], f"{ws}, on the former main, pushes nothing", r)
RL.RELEASE_REPO_URL = str(HUB)[:-4]
(STATE / "secrets/cascade-release-key").write_text("")
C._mark("rel", branch="candidate/x")
r = said(RL.push, "rel", "candidate/x")
ok("history of Cascade's default branch" in str(r), "a release workspace whose history is another repository's pushes nothing", r)
g(ahead, "fetch", "-q", "--unshallow", (T / "github/former.git").as_uri(), "main")
r = said(C.push_branch, "ahead", "lab/ahead")
ok("not the repository's" in str(r), "nor does a workspace whose store holds the whole former history", r)

code, out = cross()
ok(code == 1 and "busy (a job of it runs)" in out and g(busy, "rev-parse", "HEAD") == first and "not looked at: rel" in out, "a workspace at work is left and named, and so is a release workspace", out)
ok("edited: both it and main changed these, and its version stays: B.lean" in out, "overlapping changes are named", out)
active.write_text("#!/bin/sh\nexit 1\n")
before = {ws: g(T / "workspaces" / ws / "repo", "rev-parse", "HEAD") for ws in ("clean", "sent", "edited", "ahead", "published", "stranger", "draft")}
code, out = cross()
ok(code == 0 and "1 workspaces" in out and not (STATE / "new-root.json").exists() and before == {ws: g(T / "workspaces" / ws / "repo", "rev-parse", "HEAD") for ws in before},
   "the next run does the one that was left, and no other", (code, out))
code, out = cross()
ok(code == 0 and " 0 workspaces" in out, "and after it there is nothing to do", out)

st = lambda ws: set(C.git(ws, "status", "--porcelain", "-uall").splitlines())  # noqa: E731
ok(g(clean, "rev-parse", "HEAD") == new and not st("clean"), "a clean workspace stands on the new main", st("clean"))
ok(g(sent, "rev-parse", "HEAD") == new and not st("sent") and "sent:" not in out, "nor does one whose changes main has had show any", st("sent"))
ok(g(edited, "rev-parse", "HEAD") == new and st("edited") == {" M A.lean", " M B.lean", " D RESEARCH/P.lean", "?? New.lean", "?? RESEARCH/note.md"}, "uncommitted work is uncommitted still", st("edited"))
a = (edited / "A.lean").read_text()
ok("line one\n" in a and "line nine\n" in a and "line eighteen\n" in a and (edited / "B.lean").read_text() == "b of mine\n" and not (edited / "Gone.lean").exists()
   and (edited / "C.lean").exists() and not (edited / "RESEARCH/past.md").exists(), "a file both changed holds both changes; the rest is main's")
ok(g(ahead, "rev-parse", "HEAD~2") == new and g(ahead, "log", "-2", SAID) == were, "unpublished commits are the same ones, on the new main", (g(ahead, "log", SAID), were))
ok(g(ahead, "diff", "--name-only", new, "HEAD").split() == ["A.lean", "Mine.lean"] and st("ahead") == {" M Mine.lean"} and (ahead / "Mine.lean").read_text() == "3\n", "with what each changed, and what is not committed", st("ahead"))
former = set(g(T / "github/former.git", "rev-list", "--all").split()) | {one, two, gone}
for ws in (*before, "busy"):
    have = {x.split()[0] for x in C.git(ws, "cat-file", "--batch-all-objects", "--batch-check").splitlines() if " commit " in x}
    ok(not have & former and C.git(ws, "fsck", "--connectivity-only", check=True) is not None and C.get_ws(ws)["head_at_creation"] in (new, newpage), f"{ws}: its store holds none of the former history and is whole", have & former)
ok(C.main_base("ahead", "HEAD") == new and C.workspace_status(who, "ahead")["head"], "its base is the new main")


def backed_up(ws):
    """The backup's bundle of a workspace, restored beside a clone of the new repository."""
    out, back = T / f"{ws}.bundle", T / f"back-{ws}"
    subprocess.run(["bash", "-c", f"ROOT={T}; eval \"$(sed -n '/^ws_work()/,/^}}/p' {REPO}/CascadeServer/sbin/cascade-backup)\"; ws_work {T}/workspaces/{ws} {ws} {T}/{ws}"], check=True)
    subprocess.run(["git", "clone", "-q", str(HUB), str(back)], check=True)
    g(back, "fetch", "-q", str(out), "refs/heads/*:refs/back/*")
    return g(back, "rev-parse", f"refs/back/lab/{ws}")


ok(backed_up("ahead") == g(ahead, "rev-parse", "HEAD") and backed_up("published") == g(published, "rev-parse", "HEAD"), "the next backup restores over a clone of the new repository")
kept = {f.parent.name: f for f in C.HELD.glob("*/*.bundle")}
for ws, name, text in (("ahead", "Held.lean", "amended away"), ("old", "Retired.lean", "r")):
    g(T / "back-ahead", "fetch", "-q", str(kept[ws]), f"refs/held/*:refs/{ws}/*")
    c = g(T / "back-ahead", "for-each-ref", "--format=%(objectname)", f"refs/{ws}")
    ok(g(T / "back-ahead", "show", f"{c}:{name}") == text and g(T / "back-ahead", "rev-parse", f"{c}^") == new, f"so does the bundle of {name}")

r = said(C.publish, who, "published", bound=bound)
ok(r["push"]["pushed"] and g(HUB, "rev-parse", "lab/published^") == new, "a published branch is published again", r)
r = said(C.publish, who, "ahead", bound=bound)
ok(r["push"]["pushed"], "and unpublished work for the first time", r)
r = said(C.renew, "stranger", C.get_ws("stranger"))
ok(r is None and (stranger / "Work.lean").exists(), "renew has nothing to do", r)
r = said(C.push_branch, "draft", "atlas")
ok(r["pushed"] and st("draft") == {" M ATLAS/index.html"}, "a draft of the page stands on the page's new branch", (r, st("draft")))
have = set(g(HUB, "rev-list", "--all").split())
ok(not have & former and g(HUB, "rev-list", "--max-parents=0", "--branches=lab/*") == new,
   "the new repository has no commit of the former one", have & former)
sys.exit(1 if failed else 0)
