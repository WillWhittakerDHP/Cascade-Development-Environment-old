import Cascade.Observation
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Tests that identify an unknown family

Take the candidate families themselves as situations, and let the observation be which tests a family meets.  Then
warrant and resolution apply unchanged, one level up.  The tests determine which family of a class it is exactly when
no two members have the same hull (`resolves_family_iff`).  Separating the points of the ground set is not enough
(`separates_points_not_families`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

open Observation

theorem same_iff_hull_eq {X : Type*} {S : Set (Set X)} {D E : Set X} : Same S D E ↔ hull S D = hull S E :=
  ⟨same_hull_eq S D E, fun h T hT => (hull_same S D T hT).trans (h ▸ (hull_same S E T hT).symm)⟩

theorem resolves_family_iff {X : Type} {S K : Set (Set X)} :
    Resolves K (fun C => {T ∈ S | Hit C T}) id ↔ Set.InjOn (hull S) K := by
  have key (C D : Set X) : {T ∈ S | Hit C T} = {T ∈ S | Hit D T} ↔ hull S C = hull S D := by
    rw [← same_iff_hull_eq, Set.ext_iff]
    exact forall_congr' fun T => and_congr_right_iff
  simp only [Resolves, key]
  exact ⟨fun h C hC D hD e => h C hC D hD e, fun h C hC D hD e => h hC hD e⟩

theorem separates_points_not_families :
    let S : Set (Set (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    (∀ x y, x ≠ y → ∃ T ∈ S, x ∈ T ∧ y ∉ T) ∧ Same S {0, 1} Set.univ := by
  refine ⟨fun x y h => ?_, fun T hT => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp at h ⊢
  · rcases hT with rfl | rfl | rfl <;> simp [Hit]

end Cascade.FutureTests.Calculus
