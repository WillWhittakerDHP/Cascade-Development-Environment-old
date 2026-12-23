import CascadeMemory.Settling.Remedies.ChangingAccess

/-!
# Waiting for a test to become available

A wait is a visit that reads a test whose outcome is the same at every live case, and it counts against the allowance.
If a strategy that waits first settles the family, so does one that first reads a test offered now, provided each
outcome of the reading leaves at least the state that the wait leaves, and access and the next state are monotone in the
state (`settles_ask_of_wait`).  The proviso holds for a timetable of visits, where the next state does not depend on the
test or its outcome.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ}
  {Γ : Set X}

theorem settles_ask_of_wait [Preorder Q] (ha : Monotone acc) (hn : ∀ i o, Monotone (next · i o)) {i j : ι} {c : O}
    (hi : i ∈ acc q) (hj : ∀ x ∈ Γ, t j x = c) (hq : ∀ o, next q j c ≤ next q i o)
    (h : ∃ k, Tree.WithinFrom acc next q (.ask j k) (n + 1) ∧ settles R t (.ask j k) Γ) :
    ∃ k, Tree.WithinFrom acc next q (.ask i k) (n + 1) ∧ settles R t (.ask i k) Γ := by
  refine settlesFrom_ask_iff.2 ⟨hi, fun o => settleableFrom_mono ha hn (hq o) ?_⟩
  obtain ⟨σ, hw, hs⟩ := (settlesFrom_ask_iff.1 h).2 c
  exact ⟨σ, hw, settles_mono R t σ (show cell t Γ i o ⊆ cell t Γ j c from fun x hx => ⟨hx.1, hj x hx.1⟩) hs⟩

end Cascade.Settling.Remedies
