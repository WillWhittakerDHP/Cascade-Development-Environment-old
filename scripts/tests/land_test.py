#!/usr/bin/env python3
"""scripts/land.py on repositories made here: `git` is real, GitHub's answers are stand-ins."""
import importlib.util
import json
import pathlib
import subprocess
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("land", HERE.parent / "land.py")
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
ID = ["-c", "user.name=t", "-c", "user.email=t@example.com"]


class Landing(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        top = pathlib.Path(self.dir.name)
        self.remote, self.repo = top / "o" / "r.git", top / "work"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True)
        subprocess.run(["git", "clone", "-q", self.remote, self.repo], check=True, capture_output=True)
        for k, v in (("user.name", "t"), ("user.email", "t@example.com")):
            self.git("config", k, v)
        self.write("a", "1\n2\n3\n4\n5\n")
        self.git("push", "-q", "origin", "HEAD:main")
        self.repo_was, L.REPO, L.EVERY = L.REPO, self.repo, 0
        self.api_was, self.run_was = L.api, L.run
        L.api, L.run = self.api, self.answer
        self.result, self.refused, self.asked, self.before_move = "success", False, 0, None
        self.addCleanup(self.restore)

    def restore(self):
        L.REPO, L.api, L.run = self.repo_was, self.api_was, self.run_was

    def git(self, *a, at=None):
        return subprocess.run(["git", *a], cwd=at or self.repo, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name, text, message=None):
        (self.repo / name).write_text(text)
        self.git("add", name)
        self.git("commit", "-qm", message or f"write {name}")

    def api(self, path, *a):
        if "/actions/runs" in path:
            return {"workflow_runs": [{"conclusion": self.result}]}
        self.asked += 1
        if self.result == "startup_failure":
            return {"check_runs": []}
        return {"check_runs": [{"name": n, "status": "completed", "conclusion": self.result, "html_url": "u"} for n in ("memory / memory", "checks")]}

    def answer(self, *cmd, **kw):
        if cmd[0] != "gh":
            return self.run_was(*cmd, **kw)
        if self.before_move:
            self.before_move, act = None, self.before_move
            act()
        sha = next(x[4:] for x in cmd if x.startswith("sha="))
        ff = not self.refused and subprocess.run(["git", "merge-base", "--is-ancestor", "main", sha], cwd=self.remote).returncode == 0
        if ff:
            self.git("update-ref", "refs/heads/main", sha, at=self.remote)
        return subprocess.CompletedProcess(cmd, int(not ff), "", "" if ff else "HTTP 422")

    def heads(self):
        return self.git("for-each-ref", "--format=%(refname:short)", "refs/heads", at=self.remote).split()

    def test_several_commits_become_one_and_the_branch_goes(self):
        self.write("b", "x"), self.write("b", "y")
        with self.assertRaisesRegex(L.Stop, "2 commits become one"):
            L.land(None, False)
        self.assertEqual(L.land("One change\n\nwhy", False), 0)
        self.assertEqual(self.git("log", "--format=%s", "main", at=self.remote).split("\n"), ["One change", "write a"])
        self.assertEqual(self.git("show", "main:b", at=self.remote), "y")
        self.assertEqual(self.heads(), ["main"])
        self.assertEqual(L.land("One change", False), 0)       # main holds it: nothing is checked or pushed
        self.assertEqual(self.asked, 1)

    def test_a_failed_check_or_check_only_leaves_main(self):
        self.write("b", "x")
        main = self.git("rev-parse", "main", at=self.remote)
        self.result = "failure"
        self.assertEqual(L.land(None, False), 1)
        self.result = "success"
        self.assertEqual(L.land(None, True), 0)
        self.assertEqual((self.git("rev-parse", "main", at=self.remote), self.heads()), (main, ["main"]))

    def test_checks_that_cannot_start_are_not_waited_for(self):
        self.write("b", "x")
        self.result = "startup_failure"
        with self.assertRaisesRegex(L.Stop, "could not start"):
            L.land(None, False)

    def test_main_moves_meanwhile_and_the_change_is_checked_again(self):
        self.write("b", "x")
        def move():
            other = pathlib.Path(self.dir.name) / "other"
            subprocess.run(["git", "clone", "-q", self.remote, other], check=True, capture_output=True)
            (other / "c").write_text("z")
            self.git("add", "c", at=other)
            self.git(*ID, "commit", "-qm", "other", at=other)
            self.git("push", "-q", "origin", "HEAD:main", at=other)
        self.before_move = move
        self.assertEqual(L.land(None, False), 0)
        self.assertEqual(self.asked, 2)
        self.assertEqual(self.git("log", "--format=%s", "main", at=self.remote).split("\n"), ["write b", "other", "write a"])
        self.assertEqual(self.heads(), ["main"])

    def test_a_refusal_keeps_the_checked_commit_and_a_second_run_takes_it_up(self):
        self.write("b", "x")
        self.refused = True
        with self.assertRaisesRegex(L.Stop, "refused to move main"):
            L.land(None, False)
        left = [h for h in self.heads() if h.startswith("land/")]
        kept = self.git("rev-parse", left[0], at=self.remote)
        self.refused = False
        self.git("commit", "--amend", "-qm", "write b", "--date", "2001-01-01T00:00:00Z")
        self.assertEqual(L.land(None, False), 0)
        self.assertEqual((self.git("rev-parse", "main", at=self.remote), self.heads()), (kept, ["main"]))

    def test_a_conflict_or_uncommitted_work_stops_before_any_push(self):
        self.write("a", "1\n2\nmine\n4\n5\n")
        mine = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "--detach", "HEAD~1")
        self.write("a", "1\n2\ntheirs\n4\n5\n")
        self.git("push", "-q", "origin", "HEAD:main")
        self.git("switch", "-q", "--detach", mine)
        with self.assertRaisesRegex(L.Stop, "conflicts with main.*\n  a"):
            L.land("m", False)
        (self.repo / "a").write_text("loose")
        with self.assertRaisesRegex(L.Stop, "commit your changes"):
            L.land("m", False)
        self.assertEqual(self.heads(), ["main"])


class Planning(unittest.TestCase):
    TABLE = {"memory": ["CascadeMemory/**", "VERSIONS.json"], "oauth": ["x/oauth.py"]}

    def test_patterns(self):
        for paths, want in ((["CascadeMemory/A.lean"], ["memory"]), (["CascadeMemoryX"], []), (["x/oauth.py"], ["oauth"]),
                            ([".github/workflows/oauth.yml"], ["oauth"]), (["README.md"], []), (["VERSIONS.json", "x/oauth.py"], ["memory", "oauth"])):
            self.assertEqual(L.touches(paths, self.TABLE), want, paths)

    def test_every_planned_workflow_is_called_and_awaited_and_its_paths_exist(self):
        root = HERE.parent.parent
        table = json.loads((root / "ci/checks.json").read_text())["workflows"]
        checks = (root / ".github/workflows/checks.yml").read_text()
        awaited = checks.split("needs: [plan, repository, ")[1].split("]")[0].split(", ")
        self.assertEqual(awaited, list(table))
        for w, patterns in table.items():
            self.assertIn(f"uses: ./.github/workflows/{w}.yml", checks)
            self.assertIn("workflow_call:", (root / f".github/workflows/{w}.yml").read_text())
            # GitHub starts nothing when a called workflow asks for more than its caller grants
            if "checks: write" in (root / f".github/workflows/{w}.yml").read_text():
                self.assertIn("checks: write", checks.split(f"\n  {w}:\n")[1].split("uses:")[0])
            for p in patterns:
                self.assertTrue((root / p.removesuffix("/**")).exists(), p)


if __name__ == "__main__":
    unittest.main()
