import Mathlib

/-!
# When some branch must have contributed in both of two intervals

Each of `k` branches passes between `0` and `c` in an interval.  Totals `h₂` and `h₃` can be passed with no
branch contributing in both intervals iff `⌈h₂ / c⌉ + ⌈h₃ / c⌉ ≤ k` (`exists_none_twice_iff`).  So whether a
known storage trajectory forces a repeated contributor depends on its two totals: with three branches and
`c = 1/3`, totals `1/2, 1/2` force one and `1/3, 2/3` leave it open (`repeat_open`).
-/

set_option autoImplicit false

namespace Cascade.Balance.WindowFeasibility

/-- The ways `k` branches, each passing between `0` and `c`, pass `h` together. -/
def Shares (k : ℕ) (c h : ℚ) : Set (Fin k → ℚ) := {x | (∀ j, 0 ≤ x j ∧ x j ≤ c) ∧ ∑ j, x j = h}

theorem ceil_le_card {k : ℕ} {c h : ℚ} (hc : 0 < c) {x : Fin k → ℚ} (hx : x ∈ Shares k c h) :
    ⌈h / c⌉₊ ≤ (Finset.univ.filter fun j => 0 < x j).card := by
  rw [Nat.ceil_le, div_le_iff₀ hc, ← hx.2, ← nsmul_eq_mul,
    ← Finset.sum_filter_of_ne (p := fun j => 0 < x j) fun j _ h => lt_of_le_of_ne (hx.1 j).1 h.symm]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => (hx.1 j).2

theorem exists_shares_on {k : ℕ} {c h : ℚ} (hc : 0 < c) (hh : 0 ≤ h) {S : Finset (Fin k)}
    (hS : S.card = ⌈h / c⌉₊) : ∃ x ∈ Shares k c h, ∀ j ∉ S, x j = 0 := by
  have hle : h ≤ c * S.card := by rw [hS, mul_comm, ← div_le_iff₀ hc]; exact Nat.le_ceil _
  refine ⟨fun j => if j ∈ S then h / S.card else 0, ⟨fun j => ?_, ?_⟩, fun j hj => if_neg hj⟩
  · dsimp only
    split_ifs with hj
    · have : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
      exact ⟨by positivity, (div_le_iff₀ this).2 hle⟩
    · exact ⟨le_rfl, hc.le⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rcases eq_or_ne (S.card : ℚ) 0 with h0 | h0
    · rw [h0, mul_zero] at hle; rw [h0, zero_mul]; exact le_antisymm hh hle
    · field_simp

theorem exists_none_twice_iff {k : ℕ} {c h₂ h₃ : ℚ} (hc : 0 < c) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃) :
    (∃ x₂ ∈ Shares k c h₂, ∃ x₃ ∈ Shares k c h₃, ∀ j, ¬ (0 < x₂ j ∧ 0 < x₃ j)) ↔
      ⌈h₂ / c⌉₊ + ⌈h₃ / c⌉₊ ≤ k := by
  constructor
  · rintro ⟨x₂, hx₂, x₃, hx₃, h⟩
    refine (add_le_add (ceil_le_card hc hx₂) (ceil_le_card hc hx₃)).trans ?_
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ a b => h j ⟨a, b⟩)]
    exact (Finset.card_le_univ _).trans (by simp)
  · intro h
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (n := ⌈h₂ / c⌉₊) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨S', hS', hc'⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := ⌈h₃ / c⌉₊)
      (by rw [Finset.card_compl, hS]; rw [Fintype.card_fin]; omega)
    obtain ⟨x₂, hx₂, z₂⟩ := exists_shares_on hc hh₂ hS
    obtain ⟨x₃, hx₃, z₃⟩ := exists_shares_on hc hh₃ hc'
    refine ⟨x₂, hx₂, x₃, hx₃, fun j ⟨a, b⟩ => ?_⟩
    by_cases hj : j ∈ S
    · exact b.ne' (z₃ j fun h => Finset.mem_compl.1 (hS' h) hj)
    · exact a.ne' (z₂ j hj)

theorem repeat_open :
    (∃ x₂ ∈ Shares 3 (1/3) (1/3), ∃ x₃ ∈ Shares 3 (1/3) (2/3), ∀ j, ¬ (0 < x₂ j ∧ 0 < x₃ j)) ∧
      ∃ x₂ ∈ Shares 3 (1/3) (1/3), ∃ x₃ ∈ Shares 3 (1/3) (2/3), ∃ j, 0 < x₂ j ∧ 0 < x₃ j := by
  refine ⟨(exists_none_twice_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩
  refine ⟨![1/3, 0, 0], ⟨?_, ?_⟩, ![1/3, 1/3, 0], ⟨?_, ?_⟩, 0, ?_⟩ <;>
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ]; norm_num

end Cascade.Balance.WindowFeasibility
