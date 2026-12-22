import Organization.CellScope
import CascadeMemory.Organization.CellScope.ListingStability

open Cascade.Organization.CellScope.Listing.Counterexamples (S S2)


/-! Critic probe (A002, critic-1): does the control `cell_unstable` depend on the extension
inserting the new bearer *before* the listed one?  Same `S` as `Cascade.Organization.CellScope.Listing.Counterexamples.S`. -/

namespace Cascade.Organization.CellScope.Checks
open Cascade Cascade.Reference _root_.Organization.CellGen

/-! Insertion before is the investigator's `Cascade.Organization.CellScope.Listing.Counterexamples.S2` (bearers listed `[11, 10]`). -/

/-- append after -/
def Sa : Spec := ⟨1, [0], [10, 11], fun k b => k == 0 && b == 10⟩

/-! Pure reordering of two listed bearers: from `Sa` (`[10, 11]`) to `S2` (`[11, 10]`). -/

example : Spec.ListingExtension S Sa := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩
example : Spec.ListingExtension Sa S2 := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩

example : 10 ∈ S.org.constSet ⟨3, by decide⟩ := by decide
example : 10 ∉ S2.org.constSet ⟨3, by decide⟩ := by decide
-- appended: does 10 stay in cell 3?
#eval (decide (10 ∈ Sa.org.constSet ⟨3, by decide⟩), decide (11 ∈ Sa.org.constSet ⟨4, by decide⟩))
-- reorder alone (no new bearer): does cell 3 change?
#eval (decide (10 ∈ Sa.org.constSet ⟨3, by decide⟩), decide (10 ∈ S2.org.constSet ⟨3, by decide⟩))
/-- appending keeps 10 in cell 3 -/
example : 10 ∈ Sa.org.constSet ⟨3, by decide⟩ := by decide
/-- a listing extension that lists nothing new (pure reordering) moves 10 out of cell 3 -/
example : Spec.ListingExtension Sa S2 ∧ S2.bs.length = Sa.bs.length ∧
    10 ∈ Sa.org.constSet ⟨3, by decide⟩ ∧ 10 ∉ S2.org.constSet ⟨3, by decide⟩ :=
  ⟨⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, rfl, by decide, by decide⟩
#eval (S.classBlobBound, Sa.org.n, S2.org.n)

end Cascade.Organization.CellScope.Checks
