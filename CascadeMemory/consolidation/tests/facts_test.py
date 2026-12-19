#!/usr/bin/env python3
"""Facts, version 2, on a synthetic population (CE-38): who owns each declaration, the attributes that change a
consumer's proofs, axioms, computability, complete binders, and the rows of the constants outside the population.

Tiny Lean files are compiled in a temporary directory and read with the real dump tool.  Two namespaces each hold
a structure `Slot`, declarations somebody wrote under names that look generated (`Slot.inst`, `Slot.elim`,
`Slot.ofNat`, `Slot._scratch`), and what Lean really generates for the structure and for an inductive type.

    python3 CascadeMemory/consolidation/tests/facts_test.py            (needs the portable Lean of the tools)
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import families  # noqa: E402
import finder  # noqa: E402


def namespace(ns):
    return f"""
namespace {ns}
structure Slot where
  open_ : Bool
  size : Nat
  deriving Repr, DecidableEq

inductive Mode where
  | closed
  | absent (n : Nat)

/-! written by hand, under names that look generated -/
def Slot.inst : Slot := ⟨true, 0⟩
def Slot.conn (s : Slot) : Bool := s.open_
def Slot.body (s : Slot) : Nat := s.size
theorem Slot.elim (s : Slot) : s.body = s.size := rfl
def Slot.ofNat (n : Nat) : Slot := ⟨false, n⟩
def Slot._scratch : Nat := 3
theorem Slot.mk.sizeOf_spec' (b : Bool) (n : Nat) : (Slot.mk b n).size = n := rfl

/-! generated on demand: a matcher, equation lemmas -/
def Mode.rank : Mode → Nat
  | .closed => 0
  | .absent n => n + 1
theorem Mode.rank_closed : Mode.closed.rank = 0 := by simp [Mode.rank]
theorem Slot.mk_inj (a b : Bool) (m n : Nat) (h : Slot.mk a m = Slot.mk b n) : m = n := (Slot.mk.injEq a m b n ▸ h).2
def twice (n : Nat) : Nat := go n + go n
where
  go (k : Nat) : Nat := k

/-! attributes -/
@[simp] theorem Slot.body_mk (b : Bool) (n : Nat) : (Slot.mk b n).body = n := rfl
class Marked (α : Type) where
  mark : α
instance (priority := 50) slotMarked : Marked Slot := ⟨Slot.inst⟩
instance : Marked Nat := ⟨0⟩
@[ext] theorem Slot.ext' {{s t : Slot}} (h₁ : s.open_ = t.open_) (h₂ : s.size = t.size) : s = t := by
  cases s; cases t; simp_all
@[reducible] def SlotAlias : Type := Slot
@[ext] structure Pair where
  a : Nat
  b : Nat
namespace Local
scoped instance boolMarked : Marked Bool := ⟨true⟩
@[scoped simp] theorem conn_inst : Slot.inst.conn = true := rfl
end Local

/-! axioms, computability, binders, privacy -/
theorem uses_choice (p : Prop) : p ∨ ¬p := Classical.em p
theorem no_axioms (n : Nat) : n = n := rfl
theorem rests_on_choice (p : Prop) : ¬p ∨ p := (uses_choice p).symm
noncomputable def chosen : Nat := Classical.choice ⟨0⟩
def computed : Nat := 4
theorem needs {{α : Type}} [Nonempty α] (x : α) : x = x := rfl
theorem needs_not {{α : Type}} (x : α) : x = x := rfl
private def hidden : Nat := 7
theorem hidden_eq : hidden = 7 := rfl
end {ns}
"""


FILES = {
    "Own/A.lean": namespace("A"),
    "Own/B.lean": namespace("B"),
    # the context stops at Mathlib and at Lean's own library
    "Own/M.lean": """
import Mathlib.Order.Basic
namespace M
theorem over_mathlib {α : Type} [Preorder α] (a b : α) (h : a ≤ b) : ¬ b < a := not_lt_of_ge h
def over_core (n : Nat) : Nat := Nat.succ n
end M
""",
    "Own/M2.lean": """
import Own.M
namespace M2
def again (n : Nat) : Nat := M.over_core (Nat.succ n)
end M2
""",
}


class FactsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="facts-test-")
        root = pathlib.Path(cls.tmp.name)
        src, out, cls.dump = root / "src", root / "olean", root / "dump"
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
        units = []
        for rel in FILES:
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(FILES[rel].lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env,
                               capture_output=True, text=True)
            if p.returncode or ": error" in p.stdout:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            units.append({"id": f"research:{rel[:-5]}", "tier": "research", "modpath": rel[:-5],
                          "module": rel[:-5].replace("/", "."), "olean": str(olean), "file": rel, "state": "ok"})
        cls.units = units
        cls.args = (env, exe, key, {"lean": foundation["lean"], "foundation": "test",
                                   "foundation_kind": "server-ordinary"})
        t0 = time.time()
        finder.read_units(units, *cls.args, dump=cls.dump, jobs=2, say=lambda m: None)
        cls.read_seconds = time.time() - t0
        cls.index = json.loads((cls.dump / "INDEX.json").read_text())
        cls.rows = {}
        for u in cls.index["units"].values():
            with open(cls.dump / u["dump"], encoding="utf-8") as f:
                for line in f:
                    d = json.loads(line)
                    cls.rows[d["name"]] = d
        cls.externals = {json.loads(line)["name"]: json.loads(line)
                         for line in (cls.dump / "externals.jsonl").read_text().splitlines()}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def own(self, name):
        return self.rows[name]["own"]


if __name__ == "__main__":
    if os.environ.get("FACTS_SHOW"):
        FactsTest.setUpClass()
        for n, d in sorted(FactsTest.rows.items()):
            if d["module"] in os.environ["FACTS_SHOW"].split(","):
                print(n, "|", d["kind"], "|", json.dumps(d["own"]), "|", d["range"], "|", json.dumps(d["attrs"]),
                      d["axioms"], d["comp"])
        print(FactsTest.read_seconds, len(FactsTest.externals))
        sys.exit(0)
    unittest.main()
