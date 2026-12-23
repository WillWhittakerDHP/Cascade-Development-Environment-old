import CascadeMemory.Settling.Remedies.ChangingAccess

/-!
# Waiting for a test to become available

When the world decides which tests are offered at each visit, take as state the timetable from now on, `T : ℕ → Set ι`:
the tests `T 0` are accessible, and a visit leads to the timetable `fun d => T (d + 1)`.  Whatever is settled under a
timetable is settled under one that offers at least as much at every visit (`settleableFrom_mono`).  Having more tests
today is not enough, if fewer are offered later.

The allowance counts visits, and a wait is a visit whose outcome is known beforehand.  It is never better than reading a
test offered now, provided each outcome of the reading leaves at least the access that the wait leaves
(`settles_ask_of_wait`), as it does under a timetable.  So under a timetable a wait has a point only when nothing is
offered now.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ}
  {Γ : Set X}

theorem settles_ask_of_wait [Preorder Q] (ha : Monotone acc) (hn : ∀ i o, Monotone (next · i o)) {i j : ι} {c : O}
    (hi : i ∈ acc q) (hj : ∀ x ∈ Γ, t j x = c) (hq : ∀ o, next q j c ≤ next q i o)
    (h : ∃ k, Strat.WithinFrom acc next q (.ask j k) (n + 1) ∧ settles R t (.ask j k) Γ) :
    ∃ k, Strat.WithinFrom acc next q (.ask i k) (n + 1) ∧ settles R t (.ask i k) Γ := by
  refine settlesFrom_ask_iff.2 ⟨hi, fun o => settleableFrom_mono ha hn (hq o) ?_⟩
  obtain ⟨σ, hw, hs⟩ := (settlesFrom_ask_iff.1 h).2 c
  exact ⟨σ, hw, settles_mono R t σ (show cell t Γ i o ⊆ cell t Γ j c from fun x hx => ⟨hx.1, hj x hx.1⟩) hs⟩

end Cascade.Settling.Remedies
