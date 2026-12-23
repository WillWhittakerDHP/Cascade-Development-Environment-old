import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# The local hull over single coordinates

With one window per coordinate the local hull is the product of the coordinate projections, so by
`hull_least` the least product of coordinate sets containing the family.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

variable {ι : Type} {X : ι → Type}

theorem hull_singletons (D : Set (∀ i, X i)) :
    H (fun i => {i}) D = Set.univ.pi fun i => (· i) '' D := by
  ext x; simp [H, AgreeOn, eq_comm]

theorem hull_singletons_eq_iff (D : Set (∀ i, X i)) :
    H (fun i => {i}) D = D ↔ ∃ A : ∀ i, Set (X i), D = Set.univ.pi A := by
  refine ⟨fun h => ⟨_, (hull_singletons D ▸ h).symm⟩, ?_⟩
  rintro ⟨A, rfl⟩
  refine (hull_least _ _ _ ⟨fun i x => x i ∈ A i, fun i x y h => ?_, fun x => by simp⟩ subset_rfl).antisymm
    (subset_hull _ _)
  exact iff_of_eq (congrArg (· ∈ A i) (h i rfl))

end Cascade.Form.Splits.LocalHull
