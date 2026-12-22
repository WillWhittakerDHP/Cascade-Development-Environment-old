"""The `memory` CI job on frozen subject accounts: every command of the job, as memory.yml writes it, on a copy of the
repository whose accounts are frozen, and again after Lean that the accounts were read from is edited (which is what
converting them does).  Controls: the same edit without the freeze fails the job, and so does an edited account with it.
    python3 CascadeMemory/tools/frozen_job_test.py         (needs PyYAML; no Lean)
"""
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

import yaml

ROOT = pathlib.Path(__file__).resolve().parents[2]
T = pathlib.Path(tempfile.mkdtemp(prefix="frozen-job-"))
FROZEN = T / "CascadeMemory/subjects/FROZEN.json"
failed = 0


def ok(cond, what, extra=""):
    global failed
    failed += not cond
    print(("PASS " if cond else "FAIL ") + what + (f"\n{str(extra)[-2500:]}" if not cond else ""), flush=True)


def git(*a):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *a], cwd=T, check=True, capture_output=True)


def commit(what):
    git("add", "-A"); git("commit", "-q", "--allow-empty", "-m", what)


def sh(cmd):
    p = subprocess.run(["bash", "-eo", "pipefail", "-c", cmd], cwd=T, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def job():
    """[(step, exit code, output)] of every `run` of the job, as a pull request runs it."""
    steps = yaml.safe_load((T / ".github/workflows/memory.yml").read_text(encoding="utf-8"))["jobs"]["memory"]["steps"]
    out = []
    for s in steps:
        if "run" in s:
            cmd = re.sub(r"\$\{\{[^}]*'(--base HEAD\^1)'[^}]*\}\}", r"\1", s["run"])
            assert "${{" not in cmd, f"an expression this test does not fill in: {cmd}"
            out.append((s["name"], *sh(cmd)))
    return out


def passes(what):
    r = job()
    bad = [f"{n}:\n{o[-1200:]}" for n, c, o in r if c]
    ok(len(r) >= 3 and not bad, f"{what}: all {len(r)} commands of the memory job pass", "\n".join(bad))


try:
    files = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "-co", "--exclude-standard"], check=True, capture_output=True).stdout
    for f in filter(None, files.decode().split("\0")):
        src, dst = ROOT / f, T / f
        if src.is_file() or src.is_symlink():
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst, follow_symlinks=False)
    FROZEN.unlink(missing_ok=True)
    git("init", "-q"); commit("open")
    c, o = sh("python3 -I -B CascadeMemory/subjects_frozen.py freeze --at $(git rev-parse HEAD)")
    ok(c == 0 and FROZEN.is_file(), "the accounts are frozen", o)
    commit("frozen")
    passes("frozen")

    cited = sorted({p for f in T.glob("CascadeMemory/subjects/*/facts.json") for p in json.loads(f.read_text(encoding="utf-8"))["sources"]
                    if (T / p).is_file()})
    edit = [p for p in cited if p.endswith("Withdrawal/Core.lean") or "/Matching/" in p] or cited[:3]
    ok(len(edit) > 1, "Lean the accounts were read from is there to edit", cited)
    for p in edit:
        with open(T / p, "a", encoding="utf-8") as f:
            f.write("\n-- edited after the accounts were frozen\n")
    commit("the Lean goes on")
    passes(f"frozen, with {len(edit)} cited Lean files edited")
    c, o = sh("python3 -I -B CascadeMemory/tools/selftest.py")
    ok(c == 0 and "the Lean has gone on" in o, "the selftest passes and says why it leaves out the scenarios on accounts", o)
    c, o = sh("python3 -I -B CascadeMemory/memory.py check all")
    ok(c == 0 and "frozen" in o, "so does the check of every subject", o)
    plan = "python3 -I -B CascadeMemory/memory.py verify all --changed HEAD^1 --plan"
    c, o = sh(plan)
    ok(c == 0 and o.split() == ["subjects=", "needs_lean=false"], "and the Lean job has no account to compare", o)
    c, o = sh("python3 -I -B CascadeMemory/memory.py verify all --changed HEAD^1")
    ok(c == 0 and "frozen" in o, "nor does verify itself", o)

    acc = next(T.glob("CascadeMemory/subjects/*/account.md"))
    text = acc.read_bytes()
    acc.write_bytes(text + b"\nMore.\n")
    ok(sh("python3 -I -B CascadeMemory/subjects_frozen.py check --base HEAD^1")[0] == 1, "control: an edited account still fails it")
    acc.write_bytes(text)
    FROZEN.unlink()
    c, o = sh("python3 -I -B CascadeMemory/memory.py check all")
    ok(c != 0 and "changed after facts.json was generated" in o, "control: without the freeze the same Lean edit fails the job", o)
    ok("needs_lean=true" in sh(plan)[1], "control: and calls for Lean")
finally:
    shutil.rmtree(T, ignore_errors=True)
sys.exit(1 if failed else 0)
