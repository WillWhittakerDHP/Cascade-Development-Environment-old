import Mathlib

/-!
# When two contributors are needed in each of two intervals

With three branches, each passing at most `1/3` in an interval, a total of `1/2` needs two contributing branches
(`two_needed`), and two pairs among three branches meet.  So if a known storage trajectory gives the totals `1/2` and
`1/2`, some branch contributes in both intervals (`some_branch_twice`).  Shares are not assumed nonnegative.  Whether a
trajectory forces a repeated contributor depends on its totals: `1/3` and `2/3` do not (`repeat_open`, in
`Balance/WindowFeasibility/RepeatedContributors.lean`, where `exists_none_twice_iff` is the criterion for nonnegative
shares).
-/

namespace Cascade.Balance.WindowFeasibility

theorem two_needed (x : Fin 3 → ℚ) (hx : ∀ j, x j ≤ 1/3) (hsum : ∑ j, x j = 1/2) :
    2 ≤ (Finset.univ.filter (fun j => 0 < x j)).card := by
  by_contra h
  push_neg at h
  have hle : (Finset.univ.filter (fun j => 0 < x j)).card ≤ 1 := by omega
  have hsplit : ∑ j, x j ≤ ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), x j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < x j)]
    have : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < x j), x j ≤ 0 :=
      Finset.sum_nonpos (fun j hj => by simp at hj; linarith)
    linarith
  have hbound : ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), x j
      ≤ (Finset.univ.filter (fun j => 0 < x j)).card * (1/3 : ℚ) := by
    have := Finset.sum_le_card_nsmul (Finset.univ.filter (fun j => 0 < x j)) x (1/3)
      (fun j _ => hx j)
    simpa [nsmul_eq_mul] using this
  have hc : ((Finset.univ.filter (fun j => 0 < x j)).card : ℚ) ≤ 1 := by exact_mod_cast hle
  nlinarith

theorem overlap (A B : Finset (Fin 3)) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : (A ∩ B).Nonempty := by
  revert A B; decide

theorem some_branch_twice (x2 x3 : Fin 3 → ℚ) (h2 : ∀ j, x2 j ≤ 1/3) (h3 : ∀ j, x3 j ≤ 1/3)
    (s2 : ∑ j, x2 j = 1/2) (s3 : ∑ j, x3 j = 1/2) : ∃ j, 0 < x2 j ∧ 0 < x3 j := by
  obtain ⟨j, hj⟩ := overlap _ _ (two_needed x2 h2 s2) (two_needed x3 h3 s3)
  simp at hj
  exact ⟨j, hj⟩

end Cascade.Balance.WindowFeasibility
