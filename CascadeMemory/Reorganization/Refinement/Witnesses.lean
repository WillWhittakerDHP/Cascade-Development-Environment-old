import CascadeMemory.Reorganization.Refinement.Directional
import CascadeMemory.Reorganization.Refinement.Examples.PremiseNecessity

open Cascade.Reorganization.Refinement (OA OB OC OD OF OG rangeAB)

/-!
# Relations between the premises on a directional refinement

* `KeepsChildren` already gives the forward half of `Refines.contain` (`keepsChildren_contain_forth`).
* `Refines` is not directional for orthogonality or edges: it holds in both directions between an organization and its
  π-collapse (`refines_both_ways`), and along the removal of an edge (`refines_edge_removed`).
* In `E2_does_work` membership changes although only `KeepsChildren` fails among the five premises
  (`E2_example_other_premises`).
-/

namespace Cascade.Reorganization.Refinement
open FinHigraph Refinement

/-! ## 1. `KeepsChildren` implies the forward half of `Refines.contain` -/

theorem keepsChildren_contain_forth {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) {X Y : Fin O.n} (h : O.H.SubStar X Y) :
    O'.H.SubStar (gF g hr X) (gF g hr Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    have hz : z ∈ O.H.sub y := hyz
    have hne : O.H.sub y ≠ [] := List.ne_nil_of_mem hz
    have : gF g hr z ∈ O'.H.sub (gF g hr y) := by rw [h2 y hne]; exact List.mem_map_of_mem hz
    exact Relation.ReflTransGen.tail ih this

/-! ## 2. `Refines` is not directional for orthogonality or edges -/

theorem refines_both_ways : Refines OC OD id ∧ Refines OD OC id ∧
    OC.H.partitioned ⟨0, by decide⟩ = true ∧ OD.H.partitioned ⟨0, by decide⟩ = «false» := by
  refine ⟨(sameParts_premises OC OC.H.collapse rfl).1, ?_, by decide, by decide⟩
  exact (sameParts_premises OD OC.H rfl).1

theorem refines_edge_removed : Refines OG OF id :=
  (sameParts_premises OG OF.H rfl).1

/-! ## 3. In `E2_does_work` the other four premises hold -/

theorem E2_example_other_premises :
    KeepsLabels OA OB (keepBlobs 4 5) rangeAB ∧ KeepsPartitioned OA OB (keepBlobs 4 5) rangeAB ∧
    (∀ u v : Fin OB.n, (u, v) ∉ OB.H.edge) ∧ (∀ u v : Fin OA.n, (u, v) ∉ OA.H.edge) ∧
    (⟨4, by decide⟩ : Fin OB.n) ∈ OB.H.sub ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro X hX Y hY
    revert hX hY
    fin_cases X <;> fin_cases Y <;> decide
  · intro X hX; revert hX; fin_cases X <;> decide
  · intro u v h; cases h
  · intro u v h; cases h

end Cascade.Reorganization.Refinement
