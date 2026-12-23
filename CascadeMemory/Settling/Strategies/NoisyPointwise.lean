import CascadeMemory.Settling.Obstructions.NoisyTests

/-!
# From a noisy strategy for each case to one for all

With noisy tests a strategy is judged by an error `δ`.  A strategy for the case `x` may decline to respond; it must
respond acceptably at `x`, and respond unacceptably at no case, except with chance at most `δ`.  With finitely many
cases and outcomes, some response, and no bound on the readings, such strategies for every case and every error give,
for every error, one strategy that serves all cases, and conversely (`exists_error_le_iff_pointwise`).
-/

set_option autoImplicit false

namespace Cascade.Settling

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type} [Fintype O] {R : X → Y → Prop} {K : ι → X → O → ℝ} {A : Set ι}

/-- The demand on a strategy for the case `x`: the response `none` declines, and is acceptable except at `x`. -/
def orDecline (R : X → Y → Prop) (x x' : X) (o : Option Y) : Prop := o.elim (x' ≠ x) (R x')

theorem exists_error_le_iff_pointwise [Finite X] [Nonempty Y] (h0 : ∀ i x o, 0 ≤ K i x o)
    (h1 : ∀ i x, ∑ o, K i x o = 1) :
    (∀ δ > 0, ∃ (σ : Tree ι O Y) (n : ℕ), σ.Within A n ∧ ∀ x, σ.error R K x ≤ δ) ↔
      ∀ x, ∀ δ > 0, ∃ (σ : Tree ι O (Option Y)) (n : ℕ), σ.Within A n ∧ ∀ x', σ.error (orDecline R x) K x' ≤ δ := by
  simp only [exists_error_le_iff h0 h1]
  refine ⟨fun h x Δ hne hs => (h Δ hne hs).imp' some fun _ hy => hy, fun h Δ ⟨x, hx⟩ hs => ?_⟩
  obtain ⟨_ | y, hy⟩ := h x Δ ⟨x, hx⟩ hs
  exacts [(hy x hx rfl).elim, ⟨y, hy⟩]

end Cascade.Settling
