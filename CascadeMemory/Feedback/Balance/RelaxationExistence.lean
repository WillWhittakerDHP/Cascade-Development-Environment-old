import Mathlib
import CascadeMemory.Feedback.Balance.LowerSlope

/-!
# Relaxation along a strictly increasing residual has a solution from every start

For `G` continuous and strictly increasing with a zero `r`, the law `ds/dτ = -G s` has a solution on `[0, ∞)` with any
initial value (`exists_relaxation`).  No Lipschitz bound is needed.  The solution is the inverse of the time
`∫ dy / G y` taken to come down to `y`; where that time is bounded, as for `G y = √y` near `0`, the balance is reached
in finite time and kept.  Under the certificate `c h < m` with a continuous target, the relaxation of the loop
therefore exists from every start and approaches the balance at rate `m - c h` (`exists_loop_relaxation`).
-/

set_option autoImplicit false

open Set Filter Topology

namespace Cascade.Feedback.Balance

variable {G : ℝ → ℝ} {r s₀ : ℝ}

private theorem exists_relaxation_of_lt (hc : Continuous G) (hm : StrictMono G) (hr : G r = 0) (h₀ : r < s₀) :
    ∃ s : ℝ → ℝ, s 0 = s₀ ∧ ∀ τ, 0 ≤ τ → HasDerivAt s (-G (s τ)) τ := by
  -- above `s₀` the residual is replaced by a constant, so that the solution extends to negative times
  let g y := G (min y s₀)
  have hgc : Continuous g := hc.comp (continuous_id.min continuous_const)
  have hg {y} (hy : r < y) : 0 < g y := hr ▸ hm (lt_min hy h₀)
  let T y := -∫ x in s₀..y, (g x)⁻¹
  have hT₀ : T s₀ = 0 := by simp [T]
  have hT {y} (hy : r < y) : HasDerivAt T (-(g y)⁻¹) y := by
    have hi : ContinuousOn (fun x => (g x)⁻¹) (Ioi r) := hgc.continuousOn.inv₀ fun x hx => (hg hx).ne'
    exact (intervalIntegral.integral_hasDerivAt_right
      (hi.mono (ordConnected_Ioi.uIcc_subset h₀ hy)).intervalIntegrable
      (hi.stronglyMeasurableAtFilter isOpen_Ioi _ hy) (hi.continuousAt (Ioi_mem_nhds hy))).neg
  have hM : 0 < G s₀ := hr ▸ hm h₀
  have hL {y z} (hy : r < y) (hyz : y ≤ z) : z - y ≤ G s₀ * (T y - T z) := by
    have := (convex_Ici y).image_sub_le_mul_sub_of_deriv_le (f := T) (C := -(G s₀)⁻¹)
      (fun x hx => (hT (hy.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hT (hy.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hT (hy.trans_le (interior_subset hx))).deriv, neg_le_neg_iff]
        exact inv_anti₀ (hg (hy.trans_le (interior_subset hx))) (hm.monotone (min_le_right _ _)))
      y self_mem_Ici z hyz hyz
    have := mul_le_mul_of_nonneg_left this hM.le
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hM.ne'] at this
    linarith
  let S x := {y | r < y ∧ T y ≤ x}
  have hb x : BddBelow (S x) := ⟨r, fun y hy => hy.1.le⟩
  have hstep {a b y} (hy : y ∈ S b) : y + G s₀ * |a - b| ∈ S a := by
    have h := mul_nonneg hM.le (abs_nonneg (a - b))
    have := le_of_mul_le_mul_left ((by linarith [hL hy.1 (le_add_of_nonneg_right h)] :
      G s₀ * |a - b| ≤ G s₀ * (T y - T (y + G s₀ * |a - b|)))) hM
    exact ⟨by linarith [hy.1], by linarith [hy.2, neg_abs_le (a - b)]⟩
  have hne x : (S x).Nonempty := ⟨_, hstep (b := 0) ⟨h₀, hT₀.le⟩⟩
  let s x := sInf (S x)
  have hs x : r ≤ s x := le_csInf (hne x) fun y hy => hy.1.le
  have hsa : Antitone s := fun a b hab => csInf_le_csInf (hb b) (hne a) fun y hy => ⟨hy.1, hy.2.trans hab⟩
  have hsc : Continuous s := (LipschitzWith.of_le_add_mul ⟨G s₀, hM.le⟩ fun a b => by
    rw [← sub_le_iff_le_add]
    exact le_csInf (hne b) fun y hy => sub_le_iff_le_add.2 (csInf_le (hb a) (hstep hy))).continuous
  have hsT {y} (hy : r < y) : s (T y) = y := by
    refine le_antisymm (csInf_le (hb _) ⟨hy, le_rfl⟩) (le_csInf (hne _) fun z hz => ?_)
    by_contra! h
    nlinarith [hL hz.1 h.le, hz.2]
  have hTs {x} (hx : r < s x) : T (s x) = x := by
    by_contra hne'
    obtain ⟨y, hy⟩ := hne x
    have hlt z (hz : r < z) : T z < x := by
      by_contra! h
      obtain ⟨w, hw, rfl⟩ := isPreconnected_Ioi.intermediate_value hy.1 hz
        (fun w hw => (hT hw).continuousAt.continuousWithinAt) ⟨hy.2, h⟩
      exact hne' (by rw [hsT hw])
    obtain ⟨z, hz, hz'⟩ := exists_between hx
    exact hz'.not_ge (csInf_le (hb x) ⟨hz, (hlt z hz).le⟩)
  have hd {x} (hx : r < s x ∨ ∃ x' < x, s x' = r) : HasDerivAt s (-g (s x)) x := by
    rcases hx with hx | ⟨x', hx', e⟩
    · have := (hT hx).of_local_left_inverse hsc.continuousAt (neg_ne_zero.2 (inv_ne_zero (hg hx).ne'))
        ((hsc.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => hTs hy)
      rwa [inv_neg, inv_inv] at this
    · have e' {y} (hy : x' < y) : s y = r := le_antisymm (e ▸ hsa hy.le) (hs y)
      rw [e' hx', show g r = 0 by simp only [g, min_eq_left h₀.le, hr], neg_zero]
      exact (hasDerivAt_const x r).congr_of_eventuallyEq ((lt_mem_nhds hx').mono fun y hy => e' hy)
  refine ⟨s, by rw [← hT₀, hsT h₀], fun τ hτ => ?_⟩
  have hle : s τ ≤ s₀ := csInf_le (hb τ) ⟨h₀, hT₀.trans_le hτ⟩
  suffices HasDerivAt s (-g (s τ)) τ by simpa [g, hle] using this
  by_cases h : r < s τ ∨ ∃ x' < τ, s x' = r
  · exact hd h
  push Not at h
  refine hasDerivAt_of_hasDerivAt_of_ne (g := fun y => -g (s y)) (fun y hy => hd ?_) hsc.continuousAt
    (hgc.comp hsc).neg.continuousAt
  rcases hy.lt_or_gt with hy | hy
  · exact .inl ((hs y).lt_of_ne' (h.2 y hy))
  · exact .inr ⟨τ, hy, h.1.antisymm (hs τ)⟩

theorem exists_relaxation (hc : Continuous G) (hm : StrictMono G) (hr : G r = 0) (s₀ : ℝ) :
    ∃ s : ℝ → ℝ, s 0 = s₀ ∧ ∀ τ, 0 ≤ τ → HasDerivAt s (-G (s τ)) τ := by
  rcases lt_trichotomy r s₀ with h | rfl | h
  · exact exists_relaxation_of_lt hc hm hr h
  · exact ⟨fun _ => r, rfl, fun τ _ => by simpa [hr] using hasDerivAt_const τ r⟩
  · obtain ⟨s, h0, hs⟩ := exists_relaxation_of_lt (G := fun y => -G (-y)) (hc.comp continuous_neg).neg
      (fun a b hab => neg_lt_neg (hm (neg_lt_neg hab))) (by simpa using hr) (neg_lt_neg h)
    exact ⟨fun τ => -s τ, by simp [h0], fun τ hτ => by simpa using! (hs τ hτ).fun_neg⟩

theorem exists_loop_relaxation {pool tgt : ℝ → ℝ} {m c h : ℝ} (hS : SlopeAgg pool m) (hc : Continuous tgt)
    (hd : DownSlope tgt c) (hh : 0 ≤ h) (hgain : c * h < m) (u s₀ : ℝ) :
    ∃ r, pool r = tgt (u - h * r) ∧ ∃ s : ℝ → ℝ, s 0 = s₀ ∧
      ∀ τ, 0 ≤ τ → HasDerivAt s (-(pool (s τ) - tgt (u - h * s τ))) τ ∧
        |s τ - r| ≤ Real.exp (-(m - c * h) * τ) * |s₀ - r| := by
  obtain ⟨r, hr, -⟩ := unified_exists_unique hS hc hd hh hgain u
  have hm : StrictMono (loopG pool tgt h u) := fun a b hab => by
    nlinarith [residual_slope hS hd hh u hab.le, mul_pos (sub_pos.2 hgain) (sub_pos.2 hab)]
  obtain ⟨s, h0, hs⟩ := exists_relaxation (hS.cont.sub (hc.comp (by fun_prop))) hm (sub_eq_zero.2 hr) s₀
  exact ⟨r, hr, s, h0, fun τ hτ => ⟨hs τ hτ,
    h0 ▸ loop_relaxation_rate hS hd hh hr (fun x hx => (hs x hx).hasDerivWithinAt) hτ⟩⟩

end Cascade.Feedback.Balance
