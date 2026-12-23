import CascadeMemory.Form.LeafClaim.NativeCounting

/-!
# Lower counting needs negation

"The open holder of `OneHolder.P` has at most one leaf" is a claim without negation
(`CountingLimits.oneLeaf`).  Its denial, "at least two leaves", agrees on the completions with no negation-free claim,
even with universal quantifiers: such a claim passes from two unconnected leaves to one.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.CountingLimits

open _root_.Form _root_.Form.Pres _root_.Form.LeafClaim PortionFormulas PortionFormulas.OneHolder

theorem no_positive_two_leaves : oneLeaf.Positive ∧
    ¬ ∃ p : Claim, p.Positive ∧ ∀ G, OneHolder.P.Completes G →
      (Claim.holds OneHolder.P G Env.empty p ↔ ¬ Claim.holds OneHolder.P G Env.empty oneLeaf) := by
  refine ⟨trivial, ?_⟩
  rintro ⟨p, hp, h⟩
  have two : ¬ Claim.holds OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf := by
    rw [← Claim.eval_iff _ _ (by decide)]; decide
  have one : Claim.holds OneHolder.P Gr Env.empty oneLeaf := by
    rw [← Claim.eval_iff _ _ (by decide)]; decide
  have d (y : ℕ) : OneHolder.P.denB (dupC Gr 100 101) y 100 = OneHolder.P.denB Gr y 100 ∧
      OneHolder.P.denB (dupC Gr 100 101) y 101 = OneHolder.P.denB Gr y 100 := ⟨rfl, rfl⟩
  have hf : LeafMap OneHolder.P (dupC Gr 100 101) Gr fun _ => 100 := by
    refine ⟨by decide, by decide, fun a ha y hy => ?_⟩
    rw [← denB_iff] at hy ⊢
    rcases (by simpa [dupC, Gr] using ha : a = 101 ∨ a = 100) with rfl | rfl
    · rwa [(d y).2] at hy
    · rwa [(d y).1] at hy
  have ho : OntoLeaves OneHolder.P (dupC Gr 100 101) Gr fun _ => 100 := by
    intro b hb y hy
    obtain rfl : b = 100 := by simpa [Gr] using hb
    exact ⟨100, by decide, by rw [← denB_iff] at hy ⊢; rwa [(d y).1], rfl⟩
  exact (h _ Gr_completes).1 (holds_map_positive hf ho (by decide) (fun _ => id) p Env.empty hp
    ((h _ Gr2_completes).2 two)) one

end Cascade.Form.LeafClaim.CountingLimits
