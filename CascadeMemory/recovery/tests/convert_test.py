#!/usr/bin/env python3
"""convert.py on synthetic fixtures: what stage 8 may call an identity, how a retired record is accounted for, that
grouping keeps every record, and that a batch result which leaves something out is refused."""
import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import types
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import common            # noqa: E402
import convert as C      # noqa: E402
import lean_cite as LC   # noqa: E402
import lean_index as LI  # noqa: E402

FILE = "CascadeMemory/Successor/Meals/Soup.lean"
FIRST = """namespace Meals
def Served (n : Nat) : Prop := n = 1
theorem hot (n : Nat) (h : Served n) : n = 1 := h
theorem plain : True := trivial
theorem only_then : 1 = 1 := rfl
end Meals
"""
LATER = FIRST.replace("n = 1\n", "n = 2\n", 1).replace("theorem only_then : 1 = 1 := rfl\n", "")


def table(present, old=None, reused=()):
    return C.RS.Resolver({"schema": C.RS.SCHEMA, "present": present, "old": old or {}, "reused": list(reused),
                          "source": "fixture"})


class Stage8(unittest.TestCase):
    """One file, two versions. The later version entered the population: it changes the definition `Served`, leaves
    the text of `hot` alone and has no `only_then`."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = pathlib.Path(cls.tmp.name)
        env = {**os.environ, "GIT_CONFIG_GLOBAL": "/dev/null"}
        for k in ("AUTHOR", "COMMITTER"):
            env[f"GIT_{k}_NAME"], env[f"GIT_{k}_EMAIL"] = "t", "t@example.invalid"

        def git(*a):
            return subprocess.run(["git", "-C", str(root), *a], check=True, capture_output=True, text=True, env=env).stdout.strip()

        git("init", "-q", "-b", "main")
        (root / FILE).parent.mkdir(parents=True)
        cls.commits = []
        for text in (FIRST, LATER):
            (root / FILE).write_text(text)
            git("add", "-A")
            git("commit", "-q", "-m", "x")
            cls.commits.append(git("rev-parse", "HEAD"))
        cls.pop = LI.Population(LI.Git(root), pins=cls.commits)
        cls.versions = {"Meals/Soup.lean": git("rev-parse", f"HEAD:{FILE}")}
        cls.table = table({n: [["CascadeMemory.Meals.Soup", "Meals/Soup.lean", "s" * 32, "c" * 32, None]]
                           for n in ("Meals.Served", "Meals.hot", "Meals.plain")})

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def cite(self, decl, commit):
        row = LC.resolve(self.pop, "r1", {"decl": decl, "source": f"exp:{commit}", "path": FILE}, {})
        return C.verdict(self.pop, self.versions, self.table, row)

    def test_the_version_that_entered_is_an_identity(self):
        self.assertEqual(self.cite("Meals.hot", self.commits[1])["status"], "identity")

    def test_unchanged_text_from_an_earlier_commit_is_an_identity(self):
        self.assertEqual(self.cite("Meals.plain", self.commits[0])["status"], "identity")

    def test_same_words_over_a_changed_definition_are_not(self):
        got = self.cite("Meals.hot", self.commits[0])
        self.assertEqual((got["status"], got["standing"]), ("unverified", "changed-since"))
        self.assertNotIn("now", got)

    def test_a_declaration_gone_since_is_unresolved(self):
        got = self.cite("Meals.only_then", self.commits[0])
        self.assertEqual((got["status"], got["standing"]), ("unresolved", "absent-since"))

    def test_a_pin_that_cannot_be_read_gives_a_lead_only(self):
        got = self.cite("Meals.hot", "0" * 40)
        self.assertEqual((got["status"], got["candidates"]), ("unverified", ["Meals.hot"]))
        self.assertNotIn("now", got)

    def test_a_file_outside_the_population_is_never_an_identity(self):
        row = LC.resolve(self.pop, "r1", {"decl": "Meals.hot", "source": f"exp:{self.commits[1]}", "path": FILE}, {})
        self.assertEqual(C.verdict(self.pop, {}, self.table, row)["status"], "unverified")

    def test_replaced_missing_and_ambiguous_targets_never_become_identities(self):
        """`A_noPersp` became `A False`: an expression that names the family and loses the case. The other two are a
        name with no record and one that now ends at two declarations."""
        mod = C.RS.module_of("Meals/Soup.lean")
        here = {"Meals.Served": [[mod, "Meals/Soup.lean", "s" * 32, "c" * 32, None]],
                "Meals.warm": [[mod, "Meals/Soup.lean", "w" * 32, "d" * 32, None]]}
        ends = {
            "replaced": {"Meals.hot": [[mod, None, None, "unresolved", ["s1"], "replaced by an expression, not a declaration",
                                        ["Meals.Served False"]]]},
            "missing": {},
            "ambiguous": {"Meals.hot": [["other.One", "Meals.warm", mod, "identity", ["s1"]],
                                        ["other.Two", "Meals.Served", mod, "identity", ["s2"]]]}}
        row = LC.resolve(self.pop, "r1", {"decl": "Meals.hot", "source": f"exp:{self.commits[1]}", "path": FILE}, {})
        for name, old in ends.items():
            with self.subTest(name):
                got = C.verdict(self.pop, self.versions, table(here, old), row)
                self.assertEqual(got["status"], "unresolved")
                self.assertNotIn("now", got)
                self.assertTrue(got["why"])
        self.assertEqual(C.verdict(self.pop, self.versions, table(here, ends["replaced"]), row)["candidates"],
                         ["Meals.Served False"])


def rec(i, current=True, relations=(), concepts=(), body="# T\n\nA sentence.\n"):
    return {"id": i, "current": current, "kind": "finding", "frontmatter": {"relations": list(relations)},
            "concepts": list(concepts), "body": body, "revision": "v1"}


class Retirement(unittest.TestCase):
    def test_chain_ends_at_current_records(self):
        got = C.retirement([rec("a", False), rec("b", False, [{"supersedes": "a"}]),
                            rec("c", True, [{"carries": "b", "complete": True}])])
        self.assertEqual(got["a"]["successors"], ["c"])
        self.assertTrue(got["a"]["complete"] and got["b"]["complete"])

    def test_partial_carriage_and_dead_ends_are_read_like_current_records(self):
        got = C.retirement([rec("a", False), rec("b", True, [{"carries": "a"}]), rec("d", False),
                            rec("e", False, [{"supersedes": "f"}]), rec("f", False, [{"supersedes": "e"}])])
        self.assertEqual([i for i in got if got[i]["complete"]], [])


class Grouping(unittest.TestCase):
    def test_pack_loses_nothing_and_keeps_the_limit(self):
        size = {f"r{i}": 7 * i % 40 + 1 for i in range(50)}
        near = C.collections.defaultdict(C.collections.Counter)
        got = C.pack(size, size, near, 60)
        self.assertEqual(sorted(i for b in got for i in b), sorted(size))
        self.assertTrue(all(sum(size[i] for i in b) <= 60 for b in got))

    def test_a_record_too_large_stands_alone(self):
        self.assertEqual(C.pack(["a", "b"], {"a": 99, "b": 1}, C.collections.defaultdict(C.collections.Counter), 10),
                         [["a"], ["b"]])

    def test_placement_by_citation_then_relation_and_every_record_somewhere(self):
        rows = [{"id": "a", "citations": [{"now": "X"}]}, {"id": "b", "citations": []}, {"id": "c", "citations": []}]
        got = C.families(rows, [rec("a"), rec("b", relations=[{"extends": "a"}]), rec("c")],
                         {"X": [["CascadeMemory.Meals.Soup.Hot", "f"]]})
        self.assertEqual(got, {"a": "Meals.Soup", "b": "Meals.Soup", "c": "unplaced"})


class Accounts(unittest.TestCase):
    def test_every_line_of_an_account_is_in_exactly_one_record(self):
        with tempfile.TemporaryDirectory() as t:
            d = pathlib.Path(t) / "meals"
            d.mkdir()
            text = "# Meals\n\nIntro.\n\n## Soup {#soup}\n\nHot.\n\n### Cold {#soup-cold}\n\nNot hot.\n"
            (d / "account.md").write_text(text)
            (d / "reviews.json").write_text(json.dumps({"reviews": [{"section": "soup", "verdict": "fine", "digest": "x"}]}))
            (d / "legacy.json").write_text(json.dumps({"cards": {"a": {"disposition": "partly", "note": "stays"}}}))
            got, notes = C.subject_records(t)
            self.assertEqual("".join(r["body"] for r in got), text)
            self.assertEqual([r["id"] for r in got], ["subject:meals#opening", "subject:meals#soup", "subject:meals#soup-cold"])
            self.assertEqual(got[1]["reviews"], [{"verdict": "fine"}])
            self.assertEqual(notes["a"][0]["note"], "stays")
            (d / "reviews.json").write_text(json.dumps({"reviews": [{"section": "gone"}]}))
            with self.assertRaises(ValueError):
                C.subject_records(t)


class Held(unittest.TestCase):
    batch = {"records": [{"id": "a", "parts": [{"n": 0, "kind": "title"}, {"n": 1, "kind": "para"}, {"n": 2, "kind": "item"}]}]}
    good = {"records": [{"id": "a", "parts": [
        {"blocks": [1], "disposition": "expressed", "content": "x", "targets": ["X"], "missing": ""},
        {"blocks": [2], "disposition": "none", "content": "y", "reason": "duplicate", "of": "b", "why": "same sentence"}]}]}

    def bad(self, change):
        r = copy.deepcopy(self.good)
        change(r["records"])
        return C.problems(self.batch, r, {"X"}, {"a", "b"})

    def test_a_whole_result_is_accepted(self):
        self.assertEqual(self.bad(lambda r: None), [])

    def test_each_omission_is_refused(self):
        def part(k, **v):
            return lambda r: r[0]["parts"][k].update(v)
        for name, change in {
                "a block left out": lambda r: r[0]["parts"].pop(),
                "a record left out": lambda r: r.pop(),
                "a record given twice": lambda r: r.append(copy.deepcopy(r[0])),
                "a foreign record": lambda r: r.append({"id": "z", "parts": []}),
                "a block it does not have": part(0, blocks=[1, 9]),
                "a target that does not exist": part(0, targets=["Nope"]),
                "expressed by nothing": part(0, targets=[]),
                "nothing said about what is missing": lambda r: r[0]["parts"][0].pop("missing"),
                "a gap without a home": part(0, missing="only finite C"),
                "a gap whose home extracts nothing": part(0, missing="only finite C", missing_in=1),
                "a gap admitted in the note": part(0, note="The caveat is not in the docstring."),
                "no content": part(0, content=" "),
                "an unknown disposition": part(0, disposition="done"),
                "extract without a statement": part(0, disposition="extract", form="theorem"),
                "a route nowhere": part(0, disposition="route", to="card"),
                "none without a why": part(1, why=""),
                "none without a listed reason": part(1, reason="unimportant"),
                "a duplicate of nothing": part(1, of="q"),
                "a loss without its cost": part(1, disposition="loss", lost="x")}.items():
            with self.subTest(name):
                self.assertTrue(self.bad(change))


if __name__ == "__main__":
    unittest.main()
