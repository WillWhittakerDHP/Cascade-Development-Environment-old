#!/usr/bin/env python3
"""assess.py: what stops an integration, what is only shown, and the residual questions' keys.  No Lean.

    python3 CascadeMemory/consolidation/tests/assess_test.py
"""
import copy
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
import assess as A  # noqa: E402
import compare as C  # noqa: E402
from compare_test import NAT, base_rows, facts, row  # noqa: E402

ADOPTED = "Adopted"


def side(rows, failures=(), adopted=True):
    f = C.Facts(copy.deepcopy(rows), externals=copy.deepcopy(NAT), failures=list(failures))
    f.adopted = {ADOPTED} if adopted else set()
    return f


def without(rows, *names):
    return [r for r in rows if r["name"] not in names]


def judged(a, b, evidence=(), cites=None, unknown=None, **kw):
    return A.judge(side(a, kw.pop("fa", ())), side(b, kw.pop("fb", ())), evidence,
                   lambda ns: ({n: w for n, w in (cites or {}).items() if n in ns}, unknown), **kw)[0]


def why(doc):
    return [x["why"] for x in doc["refused"]]


ROWS = base_rows()


class Assess(unittest.TestCase):
    def test_additions_and_nothing_else(self):
        d = judged(ROWS, ROWS + [row("new")])
        self.assertEqual((d["verdict"], d["additions"], d["shown"], d["questions"]), ("may be integrated", 1, [], []))

    def test_a_removal_is_shown_and_a_cited_one_refused(self):
        b = without(ROWS, "h")
        d = judged(ROWS, b)
        self.assertEqual(d["verdict"], "may be integrated")
        self.assertEqual([(x["what"], x["names"]) for x in d["shown"]], [("gone, and cited by nothing outside the corpus", ["h"])])
        d = judged(ROWS, b, cites={"h": ["a record of the server"]})
        self.assertEqual(d["verdict"], "refused")
        self.assertEqual(d["refused"][0]["cited_by"], {"h": ["a record of the server"]})
        self.assertIn("not known", why(judged(ROWS, b, unknown="no answer"))[0])
        d = judged(ROWS, b, A.said("Drop h\n\nRemoved: h\n"), cites={"h": ["x"]}, unknown="nor asked")
        self.assertEqual((d["verdict"], d["shown"][0]["what"]), ("may be integrated", "removed, as the change says"))

    def test_a_cited_rename_is_followed_and_an_instruments_is_refused(self):
        b = [dict(r, name="theorem_h") if r["name"] == "h" else r for r in ROWS]
        d = judged(ROWS, b, cites={"h": ["a record of the server"]})
        self.assertEqual((d["verdict"], d["shown"][0]["what"], d["shown"][0]["names"]),
                         ("may be integrated", "renamed or merged, the same declaration", ["h"]))
        self.assertEqual(judged(ROWS, b, unknown="no answer")["verdict"], "may be integrated")
        d = judged(ROWS, b, cites={"h": [A.INSTRUMENT]})
        self.assertIn("a Laboratory instrument names it", why(d)[0])
        self.assertIn("registry.py", d["refused"][0]["remedy"])

    def test_a_caller_that_no_longer_compiles(self):
        b = [r for r in ROWS if r["name"] != "thm"] + [row("other", module="N")]
        moved = [dict(r, module="N") if r["name"] == "thm" else r for r in ROWS]
        d = judged(moved, [r for r in moved if r["name"] != "thm"], fb=[{"module": "N", "reason": "build_failed", "diagnostic": "type mismatch"}])
        self.assertIn("compiled before and does not now", why(d))
        q = d["questions"][0]
        self.assertEqual((q["kind"], q["asks"], q["declarations"]), ("build_failed", "Migration Assistant", ["thm"]))
        # a new file that does not compile is the corpus check's to report, not a broken caller
        d = judged(ROWS, ROWS, fb=[{"module": "Fresh", "reason": "build_failed", "diagnostic": "x"}])
        self.assertEqual(d["verdict"], "may be integrated")
        self.assertTrue(b)

    def test_adopted_mathematics_waits_for_a_candidate(self):
        a = ROWS + [row("core", "definition", ("D1", ["Nat"]), ("V9", ["Nat"]), module=ADOPTED)]
        b = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "core" else r for r in a]
        self.assertIn("adopted mathematics", why(judged(a, b))[0])
        self.assertEqual(judged(a, b, activated=True)["verdict"], "may be integrated")
        c = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "h" else r for r in a]
        d = judged(a, c)                        # the corpus's own changes are shown
        self.assertEqual((d["verdict"], d["shown"][0]["what"], d["shown"][0]["names"]), ("may be integrated", "changed (M3)", ["h"]))

    def test_a_question_keeps_its_key_while_its_evidence_stands(self):
        b = without(ROWS, "h") + [dict(ROWS[3], name="h1"), dict(ROWS[3], name="h2")]
        d = judged(ROWS, b)
        q = d["questions"][0]
        self.assertEqual((q["kind"], q["asks"], q["declarations"]), ("migration_evidence_missing", "Lexicographer", ["h"]))
        self.assertIn("unresolved", why(d)[0])
        self.assertEqual(q["key"], judged(ROWS, b + [row("unrelated")])["questions"][0]["key"])
        self.assertNotEqual(q["key"], judged(ROWS, b + [dict(ROWS[3], name="h3")])["questions"][0]["key"])

    def test_an_axiom(self):
        b = [dict(r, axioms=["sorryAx"]) if r["name"] == "thm" else r for r in ROWS]
        self.assertIn("an axiom the corpus does not accept", why(judged(ROWS, b)))

    def test_history_that_compiles_on_neither_side(self):
        old = [{"module": "Old.B", "reason": "build_failed", "diagnostic": "x"}]
        self.assertEqual(judged(ROWS, ROWS + [row("n")], fa=old, fb=old)["version"]["status"], "lower_bound")
        self.assertEqual(judged(ROWS, ROWS + [row("n")], fa=old, fb=old, historical=lambda m: True)["version"],
                         {"status": "proposed", "level": "minor", "because": ["1 additions"]})

    def test_a_comparison_that_did_not_run_is_not_a_pass(self):
        d, _ = A.judge(side(ROWS), side(ROWS), [{"bound_to": {"a": {"facts_digest": "other"}}, "kind": "rename"}])
        self.assertEqual(d["verdict"], "could not run")

    def test_what_a_commit_message_says(self):
        """It settles which of two a declaration became, and the comparison still decides whether it is the same."""
        b = without(ROWS, "h") + [dict(ROWS[3], name="h1"), dict(ROWS[3], name="h2")]
        d = judged(ROWS, b)
        self.assertIn("Moved: OLD=NEW", d["refused"][0]["remedy"])
        told = A.said("Rename h\n\nMoved: h=h1\nMoved: nonsense\nWe Removed: thm\n")
        self.assertEqual([(e["kind"], e["mapping"]) for e in told], [("move", {"declarations": [{"old": "h", "new": "h1"}], "modules": {}})])
        self.assertEqual(judged(ROWS, b, told)["verdict"], "may be integrated")
        other = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "h1" else r for r in b]
        self.assertIn("(M3)", json.dumps(judged(ROWS, other, told)))
        self.assertEqual(A.said("nothing about any declaration"), [])

    def test_a_packed_file_is_the_dump(self):
        with tempfile.TemporaryDirectory() as t:
            d = pathlib.Path(t)
            (d / "u.jsonl").write_text("".join(json.dumps(dict(r, doc="text", hyps=[])) + "\n" for r in ROWS))
            (d / "externals.jsonl").write_text("".join(json.dumps(r) + "\n" for r in NAT))
            (d / "INDEX.json").write_text(json.dumps({"schema": "S", "tool": "t", "units": {
                "foundation:M": {"state": "ok", "dump": "u.jsonl", "module": "M", "tier": "foundation", "key": "k"},
                "research:F": {"state": "failed", "module": "F", "tier": "research", "first_error": {"text": "bad"}}}}))
            C.pack(d, d / "p.json.gz")
            x, y = C.load_facts(d), C.load_facts(d / "p.json.gz")
            self.assertEqual((x.facts_digest, x.failures, x.adopted), (y.facts_digest, y.failures, y.adopted))
            self.assertEqual([{k: v for k, v in r.items() if v is not None} for r in x.decls], [{k: v for k, v in r.items() if v is not None} for r in y.decls])


if __name__ == "__main__":
    unittest.main()
