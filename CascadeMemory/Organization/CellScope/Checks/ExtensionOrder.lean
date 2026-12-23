import Organization.CellScope
import CascadeMemory.Organization.CellScope.ListingStability

open Cascade.Organization.CellScope.Listing.Counterexamples (S S2)


/-!
# Listing a new bearer before or after the listed ones

`Counterexamples.cell_unstable` lists the new bearer `11` *before* `10` (`S2`, bearers `[11, 10]`), which moves `10` out
of cell `3`.  Appending `11` instead (`Sa`) keeps `10` there, and reordering the two listed bearers of `Sa`, with
nothing new listed, moves it.
-/

namespace Cascade.Organization.CellScope.Checks
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- `S` with `11` appended. -/
def Sa : Spec := ⟨1, [0], [10, 11], fun k b => k == 0 && b == 10⟩

/-! Pure reordering of two listed bearers: from `Sa` (`[10, 11]`) to `S2` (`[11, 10]`). -/

example : Spec.ListingExtension S Sa := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩
example : Spec.ListingExtension Sa S2 := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩

example : 10 ∈ S.org.constSet ⟨3, by decide⟩ := by decide
example : 10 ∉ S2.org.constSet ⟨3, by decide⟩ := by decide
-- over `Sa`, whether 10 is in cell 3 and 11 in cell 4
#eval (decide (10 ∈ Sa.org.constSet ⟨3, by decide⟩), decide (11 ∈ Sa.org.constSet ⟨4, by decide⟩))
-- whether 10 is in cell 3, over `Sa` and over its reordering `S2`
#eval (decide (10 ∈ Sa.org.constSet ⟨3, by decide⟩), decide (10 ∈ S2.org.constSet ⟨3, by decide⟩))
/-- appending keeps 10 in cell 3 -/
example : 10 ∈ Sa.org.constSet ⟨3, by decide⟩ := by decide
/-- a listing extension that lists nothing new (pure reordering) moves 10 out of cell 3 -/
example : Spec.ListingExtension Sa S2 ∧ S2.bs.length = Sa.bs.length ∧
    10 ∈ Sa.org.constSet ⟨3, by decide⟩ ∧ 10 ∉ S2.org.constSet ⟨3, by decide⟩ :=
  ⟨⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, rfl, by decide, by decide⟩
#eval (S.classBlobBound, Sa.org.n, S2.org.n)

end Cascade.Organization.CellScope.Checks
