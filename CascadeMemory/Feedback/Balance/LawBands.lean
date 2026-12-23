import Mathlib
import CascadeMemory.Feedback.Balance.LoopWellPosedness

/-!
# Balances when the laws are known only to lie in a band

The pool lies between `p₁` and `p₂` and the target between `t₁` and `t₂`, on a part `S` of the line and on the
readings `u - h s` it gives.  Two loops decide: the largest pool with the smallest target, and the smallest pool with
the largest target.  Every continuous pair of laws in the band has a balance in `S` exactly when these two have one
(`forall_band_balance_iff`, for connected `S` and continuous edges).  If the two residuals are strictly increasing on
`S`, every balance in `S` of any pair in the band lies between the balances of the two (`band_balance_mem_Icc`).  Laws
with bounded slopes through a known point lie in such a band, whose edges are linear on each side of the point.
-/

set_option autoImplicit false

open Set

namespace Cascade.Feedback.Balance

variable {S : Set ℝ} {p₁ p₂ t₁ t₂ : ℝ → ℝ} {h u : ℝ}

theorem forall_band_balance_iff (hS : IsPreconnected S) (hp₁ : ContinuousOn p₁ S) (hp₂ : ContinuousOn p₂ S)
    (ht₁ : ContinuousOn t₁ ((u - h * ·) '' S)) (ht₂ : ContinuousOn t₂ ((u - h * ·) '' S))
    (hp : ∀ s ∈ S, p₁ s ≤ p₂ s) (ht : ∀ s ∈ S, t₁ (u - h * s) ≤ t₂ (u - h * s)) :
    (∀ p t : ℝ → ℝ, ContinuousOn p S → ContinuousOn t ((u - h * ·) '' S) → (∀ s ∈ S, p s ∈ Icc (p₁ s) (p₂ s)) →
        (∀ s ∈ S, t (u - h * s) ∈ Icc (t₁ (u - h * s)) (t₂ (u - h * s))) → ∃ s ∈ S, p s = t (u - h * s)) ↔
      (∃ s ∈ S, p₂ s = t₁ (u - h * s)) ∧ ∃ s ∈ S, p₁ s = t₂ (u - h * s) := by
  constructor
  · intro H
    exact ⟨H p₂ t₁ hp₂ ht₁ (fun s hs => ⟨hp s hs, le_rfl⟩) fun s hs => ⟨le_rfl, ht s hs⟩,
      H p₁ t₂ hp₁ ht₂ (fun s hs => ⟨le_rfl, hp s hs⟩) fun s hs => ⟨ht s hs, le_rfl⟩⟩
  · rintro ⟨⟨a, ha, ea⟩, b, hb, eb⟩ p t hpc htc hpb htb
    exact hS.intermediate_value₂ ha hb hpc (htc.comp (by fun_prop) (mapsTo_image _ S))
      ((hpb a ha).2.trans (ea.le.trans (htb a ha).1)) ((htb b hb).2.trans (eb.ge.trans (hpb b hb).1))

theorem band_balance_mem_Icc (h₁ : StrictMonoOn (loopG p₁ t₂ h u) S) (h₂ : StrictMonoOn (loopG p₂ t₁ h u) S)
    {a b s : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hs : s ∈ S) (ea : p₂ a = t₁ (u - h * a)) (eb : p₁ b = t₂ (u - h * b))
    {p t : ℝ → ℝ} (hp : p s ∈ Icc (p₁ s) (p₂ s)) (ht : t (u - h * s) ∈ Icc (t₁ (u - h * s)) (t₂ (u - h * s)))
    (es : p s = t (u - h * s)) : s ∈ Icc a b := by
  refine ⟨(h₂.le_iff_le ha hs).1 ?_, (h₁.le_iff_le hs hb).1 ?_⟩ <;> simp only [loopG] <;>
    linarith [hp.1, hp.2, ht.1, ht.2]

end Cascade.Feedback.Balance
