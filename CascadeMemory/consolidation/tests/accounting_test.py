#!/usr/bin/env python3
"""accounting.py on a tiny release: what the plan's projection settles, what it leaves open, and that a planted defect is
seen.  No Lean.

    python3 CascadeMemory/consolidation/tests/accounting_test.py
"""
import copy
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
import accounting as A  # noqa: E402
import compare as C  # noqa: E402
from compare_test import NAT, row  # noqa: E402

PLAN = {"mapping": {"namespaces": {"Form": "Cascade.Form", "Ops": "Cascade.Ops"}, "module_prefixes": {"Form": "Cascade.Form", "Ops": "Cascade.Ops"}}}


def child(parent, by="range_within_parent"):
    return {"kind": "generated", "parent": parent, "by": [by]}


ROWS = [
    row("Cascade.base", "definition", ("D", ["Nat"]), ("V0", ["Nat"]), module="Cascade.Core"),
    row("Form.f", "definition", ("D", ["Nat"]), ("V1", ["Cascade.base"]), module="Form.Basic"),
    row("Form.g", "definition", ("D", ["Nat"]), ("V2", ["Nat"]), module="Form.Basic"),
    row("Form.thm", t=("S1", ["Eq", "Nat", "Form.f"]), v=("P", ["rfl"]), module="Form.Basic"),
    row("Cascade.uses", t=("S2", ["Eq", "Nat", "Form.f"]), v=("P", ["rfl"]), module="Cascade.Top"),
    row("Cascade.alone", t=("S3", ["Eq", "Nat", "Cascade.base"]), v=("P", ["rfl"]), module="Cascade.Top"),
    row("Ops.N", "inductive", ("I", []), module="Ops.Basic", ctors=[]),
    row("Form.instAddN_form", "instance", ("J", ["Ops.N"]), ("V4", ["Ops.N"]), module="Form.Basic"),
    row("Form.sum", t=("S4", ["Eq", "Form.instAddN_form"]), v=("P", ["rfl"]), module="Form.Basic"),
    row("Audit.x", "definition", ("D", ["Nat"]), ("V5", ["Nat"]), module="Audit"),
    row("Cascade.New.c", t=("S5", ["Eq", "Form.f"]), v=("P", ["rfl"]), module="CascadeMemory.New"),
]


def whole(rows=ROWS):
    f = C.Facts(copy.deepcopy(rows), copy.deepcopy(NAT), imports={r["module"]: [] for r in rows})
    f.adopted = {r["module"] for r in rows if not r["module"].startswith("CascadeMemory")}
    return f


def sides(rows=ROWS):
    f = whole(rows)
    a = A.mathematics(f)
    today = A.part(f, lambda m: m != "Audit")
    entry, spec = A.plan_entry(PLAN, today)
    return a, today, entry, A.project(today, spec)


def said(a, b, entry, proposals="report"):
    got = C.compare(a, b, [entry], {"proposals": proposals})
    return {r["name"]: r.get("class") or r["reason"]["kind"] for r in got["records"]}, got


class Accounting(unittest.TestCase):
    def test_classes_under_the_plan(self):
        a, _, entry, (b, new, _) = sides()
        self.assertNotIn("Audit.x", a.by_name)
        self.assertNotIn("Cascade.New.c", a.by_name)
        got, res = said(a, b, entry)
        self.assertEqual({n: got[n] for n in ("Cascade.base", "Cascade.alone", "Form.f", "Form.thm", "Cascade.uses")},
                         {"Cascade.base": "M0", "Cascade.alone": "M0", "Form.f": "M1", "Form.thm": "M1", "Cascade.uses": "M1"})
        self.assertEqual(res["finding"]["additions"]["names"], ["Cascade.New.c"])
        self.assertIn("Cascade.New", {d["module"] for d in b.decls})

    def test_a_name_lean_makes_from_the_module_is_not_settled_by_the_plan(self):
        a, _, entry, (b, new, _) = sides()
        self.assertEqual(new["Form.instAddN_form"], "Cascade.Form.instAddN")       # Ops.N is under the same root now
        got, _ = said(a, b, entry)
        self.assertEqual((got["Form.instAddN_form"], got["Form.sum"]), ("migration_evidence_missing",) * 2)
        entry["mapping"]["declarations"] = {"Form.instAddN_form": "Cascade.Form.instAddN"}
        got, _ = said(a, b, entry)
        self.assertEqual((got["Form.instAddN_form"], got["Form.sum"]), ("M1", "M1"))

    def test_planted_defects_are_seen(self):
        a, _, entry, (b, _, _) = sides()
        got, res = said(a, b, entry)
        caught = {c["control"]: c for c in A.controls(a, b, [entry], res["records"])}
        self.assertEqual([c["caught"] for c in caught.values()], [True, True], caught)
        self.assertEqual(caught["a dropped declaration"]["accounting"], "gap")
        # and by hand, away from the function that plants them
        rows = [dict(d) for d in b.decls if d["name"] != "Cascade.Form.g"]
        self.assertEqual(said(a, C.Facts(rows, NAT, slimmed=True), entry)[0]["Form.g"], "M3")
        rows = [dict(d, tc=("Eq", "Nat", "Cascade.Form.g")) if d["name"] == "Cascade.uses" else dict(d) for d in b.decls]
        self.assertEqual(said(a, C.Facts(rows, NAT, slimmed=True), entry)[0]["Cascade.uses"], "M3")

    def test_a_string_follows_only_where_lean_derives_it(self):
        rows = copy.deepcopy(ROWS) + [
            row("Form.written", "definition", ("D", ["Nat"]), ("W", ["Nat"]), module="Form.Basic"),
            row("Form.instReprN.repr", "definition", ("D", ["Nat"]), ("W2", ["Nat"]), module="Form.Basic", own=child("Form.f"))]
        for r in rows[-2:]:
            r["value"]["sl"] = ["Form.f"]
        a, _, entry, (b, _, _) = sides(rows)
        got, _ = said(a, b, entry)
        self.assertEqual((got["Form.written"], got["Form.instReprN.repr"]), ("M3", "M1"))

    def test_the_candidates_merges_are_set_aside(self):
        a = sides()[0]
        merge = C.ledger_entry("merge", None, None, {"declarations": [
            {"old": "Form.g", "new": "Form.f", "old_module": "Form.Basic", "new_module": "Form.Basic"},
            {"old": "Form.g", "new": "Cascade.New.c", "old_module": "Old.Copy", "new_module": "CascadeMemory.New"}]})
        kept, aside = A.split_ledger([("foundation.json:0", [merge])], a)
        self.assertEqual(aside, {"foundation.json": [("Form.g", "Form.f")]})
        self.assertEqual([x["old_module"] for x in kept[0]["mapping"]["declarations"]], ["Old.Copy"])

    def test_the_recount_sees_a_missing_and_an_extra_declaration(self):
        a = sides()[0]
        names = [(d["module"], d["name"]) for d in a.decls]
        self.assertTrue(A.recount(a, names)["agrees"])
        got = A.recount(a, names[1:] + [("Form.Basic", "Form.unread")])
        self.assertEqual((got["agrees"], got["engine"], got["compiled_files"]), (False, len(names), len(names)))
        self.assertEqual(got["only_compiled_files"], [["Form.Basic", "Form.unread"]])


if __name__ == "__main__":
    unittest.main()
