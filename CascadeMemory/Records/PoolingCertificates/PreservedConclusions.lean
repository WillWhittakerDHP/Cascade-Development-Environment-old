import CascadeMemory.Records.PoolingCertificates.RetainedPatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Which conclusions a record of patterns preserves

A reading fixes several coordinates at once, such as subject, occasion, interpretation and channel, and a record keeps
the joint patterns on chosen sets of them.  A conclusion `Q` about the family of readings may have any arity and any
order of quantifiers.  Among the subfamilies of `B` it is a function of the record exactly when it cannot tell a family
from the largest subfamily of `B` with the same record (`preserved_iff_hull`).

If a quantity varies by at most `u i` when coordinate `i` changes, then for each set `s` whose joint patterns are kept,
the coordinates outside `s` cost at most the sum of their `u i`: a value within `ε` for one family is
within `ε` plus that sum for every family with the same record (`within_of_same_patterns`).  So a tolerance with that
much room does not need them aligned.
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

theorem preserved_iff_hull {X : Type*} (S : Set (Set X)) (B : Set X) (Q : Set X → Prop) :
    (∀ D E, D ⊆ B → E ⊆ B → Same S D E → (Q D ↔ Q E)) ↔ ∀ D ⊆ B, (Q D ↔ Q (B ∩ hull S D)) := by
  constructor
  · intro h D hD
    refine h _ _ hD Set.inter_subset_left fun T hT => ⟨fun ⟨x, hx, hxT⟩ => ?_, fun ⟨x, hx, hxT⟩ => hx.2 T hT hxT⟩
    exact ⟨x, ⟨hD hx, fun _ _ hxU => ⟨x, hx, hxU⟩⟩, hxT⟩
  · intro h D E hD hE hs
    rw [h D hD, h E hE, same_hull_eq S D E hs]

end Cascade.FutureTests.Calculus

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*}

open Classical in
theorem within_of_same_patterns [Fintype I] {𝒮 : Set (Finset I)} {F G : Set (Case I V)}
    (h : FutureTests.Calculus.Same (patterns 𝒮) F G) {s : Finset I} (hs : s ∈ 𝒮) {q : Case I V → ℝ} {u : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hq : ∀ x y, |q x - q y| ≤ ∑ i with x i ≠ y i, u i) {a ε : ℝ}
    (hF : ∀ x ∈ F, |q x - a| ≤ ε) : ∀ x ∈ G, |q x - a| ≤ ε + ∑ i ∈ sᶜ, u i := by
  intro x hx
  obtain ⟨y, hy, e⟩ := (h _ ⟨s, hs, x, rfl⟩).2 ⟨x, hx, fun _ _ => rfl⟩
  have : ∑ i with x i ≠ y i, u i ≤ ∑ i ∈ sᶜ, u i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_compl.2 fun his => (Finset.mem_filter.1 hi).2 (e i his))
      fun i _ _ => hu i
  linarith [abs_sub_le (q x) (q y) a, hq x y, hF y hy]

end Cascade.Records.PoolingCertificates
