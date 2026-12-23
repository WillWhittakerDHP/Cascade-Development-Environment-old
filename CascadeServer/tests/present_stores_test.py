"""Deploy step 76's script on synthetic stores: the free text goes, the record stays, a second run finds nothing, and a
live workspace keeps its own commits and changed files.
    python3 CascadeServer/tests/present_stores_test.py
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "CascadeServer/deploy/present_stores.py"
MARK = "PLANTED remark about the work"
T = Path(tempfile.mkdtemp(prefix="present-stores-"))
STATE = T / "state/gateway"
passed = failed = 0


def ok(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:600]}]" if not cond else ""))


def put(p, doc):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(doc if isinstance(doc, str) else json.dumps(doc))
    return p


def run(*args):
    env = {**os.environ, "CASCADE_ROOT": str(T), "CASCADE_GW_STATE": str(STATE), "CASCADE_GATEWAY_CODE": str(REPO / "CascadeServer/gateway"),
           "CASCADE_REPO_SNAPSHOT": str(T / "absent"), "PYTHONDONTWRITEBYTECODE": "1"}
    p = subprocess.run([sys.executable, str(SCRIPT), *args], env=env, capture_output=True, text=True)
    return p.returncode, json.loads(p.stdout) if p.stdout.startswith("{") else p.stdout + p.stderr


def g(where, *args):
    return subprocess.check_output(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-C", str(where), *args], text=True).strip()


def everything(root):
    return "".join(p.read_text(errors="ignore") for p in root.rglob("*") if p.is_file() and "/git/" not in str(p) and ".git" not in p.parts)


meta = put(STATE / "workspaces/one.json", {"ws": "one", "kind": "research", "branch": "lab/one", "base": "main", "purpose": MARK})
put(STATE / "workspaces/gone.json", {"ws": "gone", "retired_at": "2026-01-01", "purpose": MARK})
put(STATE / "sweep/ledger.json", {"f1": {"state": "rejected", "marks": [{"state": "rejected", "by": "x", "note": MARK}]}})
put(STATE / "sweep/editions/e.json", {"f1": {"state": "new", "marks": [{"state": "new", "note": MARK}]}})
put(STATE / "questions/Q-1.json", {"key": "Q-1", "answers": [{"response": "r", "remedy": MARK, "discovery": MARK}]})
put(STATE / "expindex/pointers.json", {"x": MARK})
call = {"tool": "existing", "args": {"name": "A.b", "query": MARK, "path": MARK}, "error": f"no {MARK!r} here", "outcome": "error"}
plain = '{"tool":"lab_status","args":{},"error":null}'            # already in today's form, whatever its spacing
day = put(T / "state/usage/2026-01-01.jsonl", json.dumps(call) + "\n" + plain + "\n{broken\n")
put(T / "state/jobs/2026-01-01.jsonl", json.dumps({"job": "j", "args": ["check", "a/B.lean", MARK]}) + "\n")

# a workspace made the old way: main's past, another branch, its own commit, prose of past work, one such file changed
src = T / "origin"
src.mkdir(); g(src, "init", "-qb", "main")
put(src / "RESEARCH/old.md", "past"); put(src / "RESEARCH/mine.md", "past"); put(src / "A.lean", "theorem a : True := trivial\n")
g(src, "add", "."); g(src, "commit", "-qm", "first"); first = g(src, "rev-parse", "HEAD")
put(src / "A.lean", "theorem b : True := trivial\n"); g(src, "commit", "-qam", "second"); base = g(src, "rev-parse", "HEAD")
g(src, "branch", "other"); g(src, "checkout", "-q", "other"); g(src, "commit", "-q", "--allow-empty", "-m", "elsewhere")
other = g(src, "rev-parse", "HEAD"); g(src, "checkout", "-q", "main")
(T / "shared/mirror").mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--mirror", str(src), str(T / "shared/mirror/repo.git")], check=True)
repo = T / "workspaces/one/repo"
repo.parent.mkdir(parents=True); (STATE / "git").mkdir()
subprocess.run(["git", "clone", "-q", f"--separate-git-dir={STATE / 'git/one.git'}", str(src), str(repo)], check=True)
g(repo, "checkout", "-qb", "lab/one"); put(repo / "B.lean", "theorem c : True := trivial\n"); g(repo, "add", "."); g(repo, "commit", "-qm", "mine")
own = g(repo, "rev-parse", "HEAD"); (repo / "RESEARCH/mine.md").write_text("changed here")

before = everything(T / "state")
code, r = run("gateway")
ok(code == 0 and r["applied"] is False and everything(T / "state") == before, "without --apply it counts and changes nothing", r)
ok(MARK not in json.dumps(r) and r["workspace purposes"] == 2 and r["usage records"] == 1 and r["job records"] == 1, "and says how many, never what", r)
code, r = run("gateway", "--apply")
after = everything(T / "state")
ok(code == 0 and MARK not in after, "every planted remark is gone", [x for x in after.splitlines() if MARK in x][:3])
ok(json.loads(meta.read_text()) == {"ws": "one", "kind": "research", "branch": "lab/one", "base": "main"}, "the rest of a record stays")
rows = day.read_text().splitlines()
ok(json.loads(rows[0])["args"]["name"] == "A.b" and rows[1:] == [plain, "{broken"], "a log keeps every line, and the ones without free text byte for byte", rows)
ok(json.loads((STATE / "questions/Q-1.json").read_text())["answers"] == [{"response": "r"}] and not (STATE / "expindex").exists(), "labels stay; the per-commit index goes")
code, r = run("gateway", "--apply")
ok(code == 0 and not any(v for k, v in r.items() if k != "applied"), "a second run finds nothing", r)

code, r = run("workspaces", "--apply")
have = lambda c: subprocess.run(["git", "-C", str(repo), "cat-file", "-e", c], capture_output=True).returncode == 0  # noqa: E731
ok(code == 0 and r["live research workspaces"] == 1, "the live workspace is cut", r)
ok(have(own) and have(base) and g(repo, "rev-parse", "HEAD") == own, "its own commit and the commit of main under it stay, by name")
ok(not have(first) and not have(other), "main's past and another branch are not in its store")
ok(not (repo / "RESEARCH/old.md").exists() and (repo / "RESEARCH/mine.md").read_text() == "changed here" and (repo / "B.lean").exists(),
   "past prose leaves the checkout; a file changed there stays")
ok("D " not in g(repo, "status", "--porcelain") and run("workspaces", "--apply")[0] == 0, "nothing reads as deleted, and it can be run again", g(repo, "status", "--porcelain"))

lib = T / "library"
put(lib / "records/source/SRC-0001.json", {"id": "SRC-0001", "type": "source", "title": "T", "stance": "rival", "notes": MARK, "bears_on": [MARK], "rivals": []})
put(lib / "records/card/CARD-0001.json", {"id": "CARD-0001", "type": "card", "statement": "S", "our_reading": MARK, "cascade_relevance": MARK})
put(lib / "records/question/OQ-0001.json", {"id": "OQ-0001", "type": "question", "question": MARK})
bridge = put(lib / "records/bridge/BRG-0001.json", {"id": "BRG-0001", "type": "bridge", "statement": "kept"})
was = bridge.read_bytes()
code, r = run("library", "--root", str(lib), "--apply")
ok(code == 0 and MARK not in everything(lib) and bridge.read_bytes() == was, "sources and cards lose their remarks; a bridge, which a verdict is pinned to, is untouched", r)
ok(json.loads((lib / "records/source/SRC-0001.json").read_text()) == {"id": "SRC-0001", "type": "source", "title": "T"}, "the source is described as before")
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
