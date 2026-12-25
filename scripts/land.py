#!/usr/bin/env python3
"""Put a change on main as one checked commit. There are no pull requests.

    land.py [-F FILE] [--check]       run in a checkout whose HEAD holds the change, committed
    land.py plan --base REV           which workflows of ci/checks.json the change since REV needs (checks.yml asks)

What stands between main and HEAD becomes one commit on the present main. It is pushed to a temporary branch
`land/...`, which starts .github/workflows/checks.yml. When its job `checks` has passed on that commit, main moves to
it and the temporary branch is deleted. If main has moved meanwhile, the change is put on the new main and checked
again. A conflict, a failed check or a refusal by GitHub stops the command and leaves main as it was.

-F FILE   the commit message (`-` reads it from standard input). It may be left out when HEAD is one commit ahead:
          that commit's message is used.
--check   run the checks and stop there. main is not touched.

Nothing in the checkout changes. A run can take from two minutes to an hour (Lean), so start it in the background.
Interrupted, it can be started again: it takes up the temporary branch that it left. It needs `git push` and `gh api`.
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
RESULT = "checks"                # the job of checks.yml that main's rule asks for
WAIT, EVERY, MOVES = 3 * 3600, 20, 5


class Stop(Exception):
    """Why nothing was landed."""


def run(*cmd, repo=None, ok=(0,), **kw):
    r = subprocess.run(cmd, cwd=repo or REPO, capture_output=True, text=True, **kw)
    if r.returncode not in ok:
        raise Stop(f"{' '.join(cmd[:3])}: {(r.stderr or r.stdout).strip()}")
    return r


def git(*a, **kw):
    return run("git", *a, **kw).stdout.strip()


def touches(paths, table):
    """The workflows of `table` that a change of `paths` needs."""
    def hit(path, pattern):
        return path.startswith(pattern[:-2]) if pattern.endswith("/**") else path == pattern
    return [w for w, patterns in table.items()
            if any(hit(p, q) for p in paths for q in [*patterns, f".github/workflows/{w}.yml"])]


def plan(base):
    paths = git("diff", "--name-only", "--no-renames", f"{base}...HEAD").splitlines()
    return touches(paths, json.loads((REPO / "ci/checks.json").read_text())["workflows"])


def one_commit(main, head, message, repo=None):
    """The change from main to `head`, as one commit on `main`; None when it changes nothing."""
    r = run("git", "merge-tree", "--write-tree", "--name-only", "--no-messages", main, head, repo=repo, ok=(0, 1))
    tree, *conflicts = r.stdout.split("\n")
    if r.returncode:
        raise Stop("conflicts with main; merge origin/main into your branch, resolve and run this again:\n  " + "\n  ".join(filter(None, conflicts)))
    if tree == git("rev-parse", f"{main}^{{tree}}", repo=repo):
        return None
    return git("commit-tree", tree, "-p", main, "-F", "-", repo=repo, input=message)


def branch_for(commit, message, repo=None):
    slug = re.sub(r"[^a-z0-9]+", "-", message.strip().splitlines()[0].lower()).strip("-")[:40].strip("-") or "change"
    return f"land/{slug}-{git('rev-parse', commit + '^{tree}', repo=repo)[:8]}"


def push(commit, branch, repo=None):
    """Push `commit` as `branch`, or take up the same change if an interrupted run left it there."""
    there = git("ls-remote", "origin", f"refs/heads/{branch}", repo=repo).split("\t")[0]
    if there:
        git("fetch", "-q", "origin", there, repo=repo)
        same = [git("rev-parse", f"{c}^{{tree}}", f"{c}^1", repo=repo) for c in (there, commit)]
        if same[0] == same[1]:
            return there
        git("push", "-q", "origin", f":refs/heads/{branch}", repo=repo)       # the same change on an older main
    git("push", "-q", "origin", f"{commit}:refs/heads/{branch}", repo=repo)
    return commit


def api(path, *a):
    return json.loads(run("gh", "api", path, *a).stdout or "null")


def started(slug, commit):
    try:
        return api(f"repos/{slug}/actions/runs?head_sha={commit}")["workflow_runs"]
    except Stop:
        return []


def verdict(slug, commit):
    """Wait for `checks` on `commit`; the failed jobs, or [] when it passed."""
    until = time.monotonic() + WAIT
    while time.monotonic() < until:
        try:
            runs = api(f"repos/{slug}/commits/{commit}/check-runs?per_page=100")["check_runs"]
        except Stop as e:                              # GitHub may fail to answer once in an hour
            print(f"  {e}", file=sys.stderr)
            runs = []
        last = [r for r in runs if r["name"] == RESULT]
        if not runs and any(w["conclusion"] == "startup_failure" for w in started(slug, commit)):
            raise Stop("GitHub could not start checks.yml as this commit has it (a mistake in a workflow file)")
        if last and all(r["status"] == "completed" for r in last):
            if all(r["conclusion"] == "success" for r in last):
                return []
            return [f"{r['name']}: {r['conclusion']}  {r['html_url']}" for r in runs
                    if r["conclusion"] not in ("success", "skipped", "neutral", None)]
        time.sleep(EVERY)
    raise Stop(f"no result after {WAIT // 3600} hours; run this again to go on waiting")


def land(message, only_check):
    if git("status", "--porcelain", "--untracked-files=no"):
        raise Stop("commit your changes first")
    slug = re.sub(r"\.git$", "", "/".join(re.split(r"[/:]", git("remote", "get-url", "origin"))[-2:]))
    head = git("rev-parse", "HEAD")
    for _ in range(MOVES):
        git("fetch", "-q", "origin", "main")
        main = git("rev-parse", "FETCH_HEAD")
        if message is None:
            ahead = git("rev-list", "--no-merges", f"{main}..{head}").splitlines()
            if len(ahead) != 1:
                raise Stop(f"{len(ahead)} commits become one: give its message with -F")
            message = git("log", "-1", "--format=%B", ahead[0])
        if not message.strip():
            raise Stop("the message is empty")
        commit = one_commit(main, head, message)
        if commit is None:
            print("main already holds this change")
            return 0
        branch = branch_for(commit, message)
        commit = push(commit, branch)
        print(f"checking {commit} on {branch}", flush=True)
        failed = verdict(slug, commit)
        if failed or only_check:
            git("push", "-q", "origin", f":refs/heads/{branch}")
            print("not landed; these failed:\n  " + "\n  ".join(failed) if failed else "all checks passed; main is untouched")
            return int(bool(failed))
        r = run("gh", "api", "-X", "PATCH", f"repos/{slug}/git/refs/heads/main", "-f", f"sha={commit}", "-F", "force=false", ok=(0, 1))
        if r.returncode == 0:
            git("push", "-q", "origin", f":refs/heads/{branch}")
            print(f"landed {commit}")
            return 0
        if git("ls-remote", "origin", "refs/heads/main").split("\t")[0] == main:
            raise Stop(f"GitHub refused to move main: {(r.stdout or r.stderr).strip()}\nthe checked commit is on {branch}")
        git("push", "-q", "origin", f":refs/heads/{branch}")
        print("main has moved; checking the change on the new main", flush=True)
    raise Stop(f"main moved {MOVES} times; run this again")


def cli(argv=None):
    ap = argparse.ArgumentParser(prog="land.py", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", nargs="?", choices=["plan"])
    ap.add_argument("--base")
    ap.add_argument("-F", dest="file")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    try:
        if a.command:
            print("run=" + json.dumps(plan(a.base or "origin/main")))
            return 0
        message = None if a.file is None else sys.stdin.read() if a.file == "-" else pathlib.Path(a.file).read_text()
        return land(message, a.check)
    except Stop as e:
        print(f"not landed: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(cli())
