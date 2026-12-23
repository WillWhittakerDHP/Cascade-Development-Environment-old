import Cascade.Reference.Varying
import CascadeMemory.Reference.Supplier.NoAtoms
import CascadeMemory.Reference.Tokens.Identification

/-!
# An interval that leaves a placement open

The interval `Vopen` admits a supplier that places bearer 0 under whole 0 and one that does not
(`placement_open_in_interval`).
-/

open Cascade Cascade.Reference
open Supplier (noAtoms)
open Tokens (Aat)

namespace Cascade.Reference.Placement

/-- The interval in which nothing is known and "bearer 0 is a constituent of whole 0" is possible.  Placement here is an
atom between bearer and whole, not `Org.μ`. -/
def Vopen : AtomInterval := ⟨1, [], [(.constituent 0, 0)]⟩

theorem placement_open_in_interval :
    Aat 0 ∈ Vopen.family ∧ noAtoms ∈ Vopen.family ∧ (Aat 0).constituent 0 0 ∧ ¬ noAtoms.constituent 0 0 := by
  refine ⟨⟨by simp [Vopen], ?_⟩, ⟨by simp [Vopen], ?_⟩, ⟨rfl, rfl⟩, id⟩
  · intro k b h
    cases k <;> simp_all [Atoms.holds, Aat, Vopen]
  · intro k b h
    cases k <;> simp_all [Atoms.holds, noAtoms]

end Cascade.Reference.Placement
