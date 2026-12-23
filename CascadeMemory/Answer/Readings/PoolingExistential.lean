import CascadeMemory.Answer.Readings.Pooling

/-!
# Existential conclusions about pooled readings

Each admitted slice lies in the pool, so a conclusion that grows with the evidence passes from any admitted reading
to the pool, and one that shrinks passes from the pool to every admitted reading.  A pair of cases found in the pool
may come from two readings, so the pool can show a combination that no reading shows.
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Pooling

variable {R S : Type}

theorem subset_pool {A : Set R} (J : R → Set S) {r : R} (hr : r ∈ A) : J r ⊆ pool A J :=
  fun _ hx => ⟨r, hr, hx⟩

theorem exists_pool_iff (A : Set R) (J : R → Set S) (φ : S → Prop) :
    (∃ x ∈ pool A J, φ x) ↔ ∃ r ∈ A, ∃ x ∈ J r, φ x := by
  simpa using not_congr (unary_pool_iff A J fun x => ¬ φ x)

theorem exists_pair_pool_iff (A : Set R) (J : R → Set S) (ψ : S → S → Prop) :
    (∃ x ∈ pool A J, ∃ y ∈ pool A J, ψ x y) ↔
      ∃ r ∈ A, ∃ t ∈ A, ∃ x ∈ J r, ∃ y ∈ J t, ψ x y := by
  simpa using not_congr (pairwise_pool_iff A J fun x y => ¬ ψ x y)

/-- Two readings with one case each.  A per-case conclusion holds under one reading and not of the pool; no reading
has two distinct cases, and the pool has.  If the cases are records to be combined, each holds under some reading and
no reading makes both hold: pooling each over its readings first hides that they are incompatible. -/
theorem singleton_slices :
    let J : Bool → Set Bool := fun r => {r}
    ((∀ x ∈ J true, x = true) ∧ ¬ ∀ x ∈ pool Set.univ J, x = true) ∧
      (∀ r, ¬ ∃ x ∈ J r, ∃ y ∈ J r, x ≠ y) ∧ ∃ x ∈ pool Set.univ J, ∃ y ∈ pool Set.univ J, x ≠ y := by
  simp [pool]

end Cascade.Answer.Readings.Pooling
