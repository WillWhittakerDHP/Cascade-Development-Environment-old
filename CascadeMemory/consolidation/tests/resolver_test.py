#!/usr/bin/env python3
"""The shared resolver (CE-39.6): a synthetic table for each kind of answer, then the retained evidence itself.

    python3 CascadeMemory/consolidation/tests/resolver_test.py        (no Lean)
"""
import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import resolver as R  # noqa: E402

ROW = lambda m, n: [m, m.replace(".", "/") + ".lean", f"s-{n}", f"c-{n}", None]
TABLE = {
    "schema": R.SCHEMA, "source": {}, "reused": ["New.taken"],
    "present": {"New.kept": [ROW("New.M", "kept")], "New.general": [ROW("New.M", "general")],
                "New.taken": [ROW("New.M", "taken")], "New.other": [ROW("New.N", "other")],
                "New.stays": [ROW("New.M", "stays")]},
    "old": {"Old.a": [["Old.M", "New.kept", "New.M", "identity", ["1", "2"]]],
            "Old.copy": [["Old.C", "New.kept", "New.M", "identity", ["1"]]],
            "Old.special": [["Old.M", "New.general", "New.M", "correspondence", ["1"]]],
            "Old.two": [["Old.M", "New.kept", "New.M", "identity", ["1"]],
                        ["Old.N", "New.other", "New.N", "identity", ["1"]]],
            "New.taken": [["Old.M", "New.other", "New.N", "identity", ["2"]]],
            "Old.gone": [["Old.M", None, None, "unresolved", ["2"], "removed (scratch)", []]]}}


class TableTest(unittest.TestCase):
    def setUp(self):
        self.r = R.Resolver(TABLE)

    def test_identity_follows_moves_and_compares_the_cited_digest(self):
        got = self.r.resolve("Old.a", digests="s-kept")
        self.assertEqual((got["status"], got["now"]["name"], got["now"]["statement"]), ("identity", "New.kept", "same"))
        self.assertEqual(self.r.resolve("Old.a", digests="earlier")["now"]["statement"], "changed")
        self.assertEqual(self.r.resolve("Old.a")["now"]["statement"], "unknown")
        self.assertEqual(self.r.resolve("New.stays")["status"], "identity")

    def test_a_survivor_that_is_not_the_same_statement_is_a_correspondence(self):
        got = self.r.resolve("Old.special")
        self.assertEqual((got["status"], got["now"]["name"]), ("correspondence", "New.general"))

    def test_an_ambiguous_name_needs_its_module_or_digest(self):
        got = self.r.resolve("Old.two")
        self.assertEqual((got["status"], got["candidates"]), ("unresolved", ["New.kept", "New.other"]))
        self.assertEqual(self.r.resolve("Old.two", module="Old.N")["now"]["name"], "New.other")
        self.assertEqual(self.r.resolve("Old.two", file="CascadeMemory/Successor/Old/N.lean")["now"]["name"], "New.other")
        self.assertEqual(self.r.resolve("Old.two", digests="s-kept")["now"]["name"], "New.kept")

    def test_a_reused_name_is_not_assumed_to_be_its_present_holder(self):
        self.assertIn("reused", self.r.resolve("New.taken")["why"])
        self.assertEqual(self.r.resolve("New.taken", digests="s-taken")["now"]["name"], "New.taken")
        self.assertEqual(self.r.resolve("New.taken", module="Old.M")["now"]["name"], "New.other")
        self.assertEqual(self.r.resolve("New.taken", module="New.M")["now"]["name"], "New.taken")

    def test_what_cannot_be_followed_says_why(self):
        self.assertEqual(self.r.resolve("Old.gone")["why"], "removed (scratch)")
        for name in ("Old.{a,b}", "Old.*", "", "one or two"):
            self.assertEqual(self.r.resolve(name)["status"], "unresolved", name)
        self.assertIn("no migration records one", self.r.resolve("Never.was")["why"])

    def test_same_is_settled_or_says_it_is_not(self):
        self.assertIs(self.r.same("Old.a", "Old.copy"), True)          # one survivor, two commissions
        self.assertIs(self.r.same("Old.a", "New.other"), False)
        self.assertIs(self.r.same("Old.two", "New.kept"), None)        # ambiguous: the caller fails closed
        self.assertIs(self.r.same("Old.gone", "New.kept"), None)
        self.assertIs(self.r.same({"name": "Old.two", "module": "Old.N"}, "New.kept"), False)


class EvidenceTest(unittest.TestCase):
    """The retained ledgers, with a small set of present declarations."""

    def test_the_ledgers_compose_and_the_table_can_be_made_again(self):
        names = {"Cascade.Settling.FreeAccess.settlesAt_full_cell": "CascadeMemory.Settling.Strategies.FreeAccess",
                 "Cascade.Relational.comp": "Cascade.Relational"}
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            (tmp / "facts.jsonl").write_text("".join(json.dumps(
                {"name": n, "module": m, "file": m.replace(".", "/") + ".lean",
                 "digests": {"statement": "s", "closure": "c", "gloss": None}}) + "\n" for n, m in names.items()))
            for out in ("one.json", "two.json"):
                with contextlib.redirect_stdout(io.StringIO()):
                    R.build(tmp, tmp / out)
            self.assertEqual((tmp / "one.json").read_bytes(), (tmp / "two.json").read_bytes())
            r = R.Resolver(tmp / "one.json")
        got = r.resolve("A009.FreeAccess.settlesAt_full_cell")
        self.assertEqual((got["status"], got["now"]["name"]),
                         ("identity", "Cascade.Settling.FreeAccess.settlesAt_full_cell"))
        self.assertTrue(got["via"])

    def test_a_directory_that_is_not_an_identifier_is_quoted_as_the_ledger_quotes_it(self):
        self.assertEqual(R.module_of("CascadeMemory/Successor/COMMISSIONS/B3-A08/x/Critic.lean"),
                         "COMMISSIONS.«B3-A08».x.Critic")
        import compare
        self.assertEqual(compare._module_of_file("CascadeMemory/Successor/COMMISSIONS/B3-A08/x/Critic.lean"),
                         "COMMISSIONS.«B3-A08».x.Critic")


if __name__ == "__main__":
    unittest.main()
