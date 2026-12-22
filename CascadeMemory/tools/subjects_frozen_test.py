"""The frozen subject accounts: what the check refuses and allows, on a copy.  python3 CascadeMemory/tools/subjects_frozen_test.py"""
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parents[1]
T = pathlib.Path(tempfile.mkdtemp(prefix="frozen-"))
M = T / "CascadeMemory"
failed = 0


def ok(cond, what, extra=""):
    global failed
    failed += not cond
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:300]}]" if not cond else ""))


def run(*a, tool="subjects_frozen.py"):
    p = subprocess.run([sys.executable, "-I", "-B", str(M / tool), *a], capture_output=True, text=True, cwd=T)
    return p.returncode, p.stdout + p.stderr


git = lambda *a: subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *a], cwd=T, check=True, capture_output=True)  # noqa: E731
shutil.copytree(HERE, M, ignore=shutil.ignore_patterns(".git", "__pycache__", "index", "Histories", "Inherited"))
S = M / "subjects"
(S / "FROZEN.json").unlink(missing_ok=True)
git("init", "-q"); git("add", "-A"); git("commit", "-qm", "open")
try:
    ok(run("check")[0] == 0 and "not frozen" in run("check")[1], "accounts that are not frozen pass, and it says so")
    c, o = run("freeze", "--at", "abc1234")
    ok(c == 0 and run("check")[0] == 0, "freezing records them, and the check passes", o)
    ok(run("freeze", "--at", "abc1234")[0] != 0, "frozen accounts are not frozen again over new digests")
    git("add", "-A"); git("commit", "-qm", "frozen")
    ok(run("check", "--base", "HEAD")[0] == 0 and run("check", "--base", "HEAD~1")[0] == 0, "the change that freezes passes against its base")
    acc = S / "withdrawal/account.md"
    text = acc.read_bytes()
    acc.write_bytes(text + b"\nMore.\n")
    c, o = run("check")
    ok(c == 1 and "changed: withdrawal/account.md" in o, "an edited account is refused, named", o)
    (S / "FROZEN.json").unlink(); run("freeze", "--at", "abc1234")
    c, o = run("check", "--base", "HEAD")
    ok(run("check")[0] == 0 and c == 1 and "written once" in o, "an edit that brings its own digests is refused against its base", o)
    git("checkout", "-q", "--", ".")
    (S / "matching/new.md").write_text("x")
    ok(run("check")[0] == 1, "an added file is refused")
    (S / "matching/new.md").unlink()
    (S / "matching/facts.json").unlink()
    ok(run("check")[0] == 1, "removing part of a subject is refused")
    shutil.rmtree(S / "matching")
    ok(run("check", "--base", "HEAD")[0] == 0, "removing a whole subject is allowed")
    (S / "cards.md").unlink()
    ok(run("check")[0] == 0, "and a shared file")
    shutil.rmtree(S)
    ok(run("check", "--base", "HEAD")[0] == 0, "and all of it")
    git("checkout", "-q", "--", ".")
    (S / "FROZEN.json").unlink()
    c, o = run("check", "--base", "HEAD")
    ok(c == 0 and "as it froze them" in o, "removing FROZEN.json alone, to reverse the freeze, is allowed", o)
    acc.write_bytes(text + b"\nMore.\n")
    c, o = run("check", "--base", "HEAD")
    ok(c == 1 and "changed: withdrawal/account.md" in o, "removing it and editing an account in one change is refused, named", o)
    ok(run("check")[0] == 0, "control: without its base the same tree says nothing")
    acc.write_bytes(text); (S / "matching/new.md").write_text("x")
    ok(run("check", "--base", "HEAD")[0] == 1, "so is removing it and adding a file")
    (S / "matching/new.md").unlink(); shutil.rmtree(S / "matching")
    ok(run("check", "--base", "HEAD")[0] == 0, "removing it with a whole subject is allowed")
    git("checkout", "-q", "--", ".")
    for cmd in (["build", "all"], ["facts", "matching"], ["add", "matching", "x"], ["review", "matching", "x"], ["new", "third"], ["revision", "open", "x"]):
        c, o = run(*cmd, tool="memory.py")
        ok(c != 0 and "frozen" in o, f"memory.py {cmd[0]} refuses on frozen accounts", o)
    c, o = run("show", "matching", tool="memory.py")
    ok(c == 0, "memory.py show still reads", o)
    st = subprocess.run(["git", "status", "--porcelain"], cwd=T, capture_output=True, text=True).stdout
    ok(st == "", "nothing was written", st)
    (S / "FROZEN.json").unlink()
    c, o = run("build", "all", tool="memory.py")
    ok("frozen" not in o, "with FROZEN.json removed the commands work again", o)
finally:
    shutil.rmtree(T)
sys.exit(1 if failed else 0)
