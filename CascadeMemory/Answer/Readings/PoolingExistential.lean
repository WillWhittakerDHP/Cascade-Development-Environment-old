import CascadeMemory.Answer.Readings.Pooling

/-!
# Existential conclusions about pooled readings

Each admitted slice lies in the pool (`subset_pool`), so a conclusion that grows with the evidence passes from any
admitted reading to the pool, and one that shrinks passes from the pool to every admitted reading.  A pair of cases
found in the pool may come from two readings (`exists_pair_pool_iff`), so the pool can have two distinct cases where no
reading has (`singleton_slices`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Pooling

open Sufficiency.PointDetermination (ext)

variable {R S : Type}

theorem subset_pool {A : Set R} (J : R → Set S) {r : R} (hr : r ∈ A) : J r ⊆ ext J A :=
  fun _ hx => ⟨r, hr, hx⟩

theorem exists_pool_iff (A : Set R) (J : R → Set S) (φ : S → Prop) :
    (∃ x ∈ ext J A, φ x) ↔ ∃ r ∈ A, ∃ x ∈ J r, φ x := by
  simpa using not_congr (unary_pool_iff A J fun x => ¬ φ x)

theorem exists_pair_pool_iff (A : Set R) (J : R → Set S) (ψ : S → S → Prop) :
    (∃ x ∈ ext J A, ∃ y ∈ ext J A, ψ x y) ↔
      ∃ r ∈ A, ∃ t ∈ A, ∃ x ∈ J r, ∃ y ∈ J t, ψ x y := by
  simpa using not_congr (pairwise_pool_iff A J fun x y => ¬ ψ x y)

theorem singleton_slices :
    let J : Bool → Set Bool := fun r => {r}
    ((∀ x ∈ J true, x = true) ∧ ¬ ∀ x ∈ ext J Set.univ, x = true) ∧
      (∀ r, ¬ ∃ x ∈ J r, ∃ y ∈ J r, x ≠ y) ∧ ∃ x ∈ ext J Set.univ, ∃ y ∈ ext J Set.univ, x ≠ y := by
  simp [ext]

end Cascade.Answer.Readings.Pooling
