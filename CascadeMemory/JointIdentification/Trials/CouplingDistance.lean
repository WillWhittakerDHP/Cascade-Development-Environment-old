import CascadeMemory.Histories.JointReturns.CouplingLikelihood

/-!
# How likely a single record is to show a coupling

Let `p` be a supplied joint law of two records under one course, and let separate courses give them independently with
the marginal laws.  The distance of `p` from that product is `D = ∑ z, max (p z - separate p z) 0`, the largest
difference of the two laws on an event.  Under `p` the likelihood ratio stays at most `t ≥ 1` with probability at most
`t * (1 - D)`, and exceeds `t > 0` with probability `q` only if `(1 - 1 / t) * q ≤ D`.  So a given threshold above `1`
is passed with probability near `1` when `D` is near enough to `1`, and seldom when `D` is small.  For repeated records see
`tendsto_likelihoodRatio_iff`.
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Trials

open Finset Histories.JointReturns.CouplingLikelihood

variable {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ} {t : ℝ}

theorem prob_ratio_le (h0 : ∀ z, 0 ≤ p z) (h1 : ∑ z, p z = 1) (ht : 1 ≤ t) :
    ∑ z with p z / separate p z ≤ t, p z ≤ t * (1 - ∑ z, max (p z - separate p z) 0) := by
  have hs : ∀ z, 0 ≤ separate p z := fun z => mul_nonneg (sum_nonneg fun _ _ => h0 _) (sum_nonneg fun _ _ => h0 _)
  rw [← h1, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  have e : p z - max (p z - separate p z) 0 = min (separate p z) (p z) := by
    rw [← min_sub_sub_left, sub_sub_cancel, sub_zero]
  rw [e]
  split_ifs with h
  · rcases (h0 z).eq_or_lt with hz | hz
    · rw [← hz]; exact mul_nonneg (by linarith) (le_min (hs z) le_rfl)
    · rw [div_le_iff₀ (separate_pos h0 hz)] at h
      rw [mul_min_of_nonneg _ _ (by linarith)]
      exact le_min h (le_mul_of_one_le_left hz.le ht)
  · exact mul_nonneg (by linarith) (le_min (hs z) (h0 z))

theorem prob_lt_ratio_le (h0 : ∀ z, 0 ≤ p z) (ht : 0 < t) :
    (1 - 1 / t) * ∑ z with t < p z / separate p z, p z ≤ ∑ z, max (p z - separate p z) 0 := by
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split_ifs with h
  · refine le_max_of_le_left ?_
    have hz : 0 < p z := (h0 z).lt_of_ne fun e => by rw [← e, zero_div] at h; linarith
    rw [lt_div_iff₀ (separate_pos h0 hz)] at h
    have : separate p z ≤ p z / t := by rw [le_div_iff₀ ht]; linarith
    calc (1 - 1 / t) * p z = p z - p z / t := by ring
      _ ≤ _ := by linarith
  · exact le_max_right _ _

end Cascade.JointIdentification.Trials
