import CascadeMemory.Histories.JointReturns.CouplingLikelihood

/-!
# Likelihood ratio of a coupling against the product of its marginals

Let `p` be a joint law of two records and `separate p` the product of its marginal laws.  Their distance is
`D = ∑ z, max (p z - separate p z) 0`, the largest excess of the probability of an event under `p` over its
probability under `separate p` (`isGreatest_sum_sub_separate`).  Under `p` the likelihood ratio stays at most `t ≥ 1`
with probability at most `t * (1 - D)` (`prob_ratio_le`), and exceeds `t > 0` with probability `q` only if
`(1 - 1 / t) * q ≤ D` (`prob_lt_ratio_le`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Trials

open Finset Histories.JointReturns.CouplingLikelihood

variable {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ} {t : ℝ}

theorem isGreatest_sum_sub_separate (p : α × β → ℝ) :
    IsGreatest (Set.range fun A : Finset (α × β) => ∑ z ∈ A, (p z - separate p z))
      (∑ z, max (p z - separate p z) 0) := by
  classical
  refine ⟨⟨univ.filter fun z => separate p z < p z, ?_⟩, ?_⟩
  · simp only [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · exact (max_eq_left (sub_nonneg.2 h.le)).symm
    · exact (max_eq_right (sub_nonpos.2 (not_lt.1 h))).symm
  · rintro _ ⟨A, rfl⟩
    exact (sum_le_sum fun z _ => le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun z _ _ => le_max_right _ _)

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
