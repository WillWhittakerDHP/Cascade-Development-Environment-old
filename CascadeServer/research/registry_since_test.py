#!/usr/bin/env python3
"""apply.sh refuses a commit from before the commission registry was renewed, over a renewed registry alone.

Runs apply.sh itself on a repository of three commits (before, the renewal, after) in a throwaway directory."""
import os
import pathlib
import subprocess
import sys
import tempfile

APPLY = pathlib.Path(__file__).resolve().parents[1] / "deploy/apply.sh"
failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {seen}"))


with tempfile.TemporaryDirectory() as d:
    T = pathlib.Path(d); src, registry = T / "src", T / "commissions/repo"
    env = {"PATH": os.environ["PATH"], "HOME": d, "GIT_CONFIG_COUNT": "3", "GIT_CONFIG_KEY_0": "safe.directory", "GIT_CONFIG_VALUE_0": "*",
           "GIT_CONFIG_KEY_1": "user.name", "GIT_CONFIG_VALUE_1": "t", "GIT_CONFIG_KEY_2": "user.email", "GIT_CONFIG_VALUE_2": "t@t"}

    def git(*a):
        return subprocess.run(["git", "-C", str(src), *a], check=True, capture_output=True, text=True, env=env).stdout.strip()
    (src / "CascadeServer/deploy").mkdir(parents=True); registry.mkdir(parents=True)
    subprocess.run(["git", "init", "-q", "-b", "main", str(src)], check=True, env=env)
    (src / "CascadeServer/deploy/60-x.sh").write_text("true\n"); git("add", "-A")
    before, since, after = [git("commit", "-q", "--allow-empty", "-m", m) or git("rev-parse", "HEAD") for m in ("before", "renewed", "after")]
    git("remote", "add", "origin", str(src)); git("fetch", "-q", "origin")

    def apply(commit, *how):
        p = subprocess.run(["bash", str(APPLY), *how, commit, "60"], capture_output=True, text=True, env={
            **env, "CASCADE_DEPLOY_SRC": str(src), "CASCADE_DEPLOY_LOG": str(T / "log"), "CASCADE_DEPLOYED_FILE": str(T / "deployed"),
            "CASCADE_DEPLOY_LOCK": str(T / "lock"), "CASCADE_COMMISSIONS_ROOT": str(registry.parent), "CASCADE_REGISTRY_SINCE": since})
        return p.returncode, p.stdout + p.stderr
    code, out = apply(before); ok(code == 0, "a host without a renewed registry takes any commit of main", out)
    (registry / "REGISTRY.json").write_text("{}")
    for c, what in ((since, "the renewal itself"), (after, "a later commit")):
        code, out = apply(c); ok(code == 0, f"over a renewed registry {what} is taken", out)
    code, out = apply(before, "--rollback", "a reason")
    ok(code != 0 and "before the commission registry was renewed" in out, "an earlier one is refused, though a rollback was asked for", out)
sys.exit(1 if failed else 0)
