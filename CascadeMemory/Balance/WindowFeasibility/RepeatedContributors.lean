import Mathlib

/-!
# When some branch must have contributed in both of two intervals

Each of `k` branches passes between `0` and `c` in an interval, `c > 0`.  Nonnegative totals `h₂` and `h₃` can be
passed with no branch contributing in both intervals iff `⌈h₂ / c⌉ + ⌈h₃ / c⌉ ≤ k` (`exists_none_twice_iff`).  So whether a
known storage trajectory forces a repeated contributor depends on its two totals: with three branches and
`c = 1/3`, totals `1/2, 1/2` force one and `1/3, 2/3` leave it open (`repeat_open`).
-/

set_option autoImplicit false

namespace Cascade.Balance.WindowFeasibility

/-- The ways `k` branches, each passing between `0` and `c`, pass `h` together. -/
def Shares {F : Type*} [Field F] [LinearOrder F] (k : ℕ) (c h : F) : Set (Fin k → F) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ c) ∧ ∑ j, x j = h}

section General

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ}

theorem card_contributors_bounds {a c h : F} {x : Fin k → F} (hx : x ∈ Shares k c h)
    (ha : ∀ j, 0 < x j → a ≤ x j) :
    #{j | 0 < x j} * a ≤ h ∧ h ≤ #{j | 0 < x j} * c := by
  rw [← hx.2, ← Finset.sum_filter_of_ne (p := fun j => 0 < x j) fun j _ h =>
    lt_of_le_of_ne (hx.1 j).1 h.symm, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact ⟨card_nsmul_le_sum _ _ _ fun j hj => ha j (mem_filter.1 hj).2,
    sum_le_card_nsmul _ _ _ fun j _ => (hx.1 j).2⟩

theorem equal_shares {a c h : F} (hc : 0 ≤ c) (hh : 0 ≤ h) {S : Finset (Fin k)} (h1 : #S * a ≤ h)
    (h2 : h ≤ #S * c) :
    ∃ x ∈ Shares k c h, (∀ j, 0 < x j → a ≤ x j) ∧ ∀ j, 0 < x j ↔ j ∈ S ∧ 0 < h := by
  have pos : ∀ j ∈ S, (0 : F) < #S := fun j hj => by exact_mod_cast card_pos.2 ⟨j, hj⟩
  refine ⟨fun j => if j ∈ S then h / #S else 0, ⟨fun j => ?_, ?_⟩, fun j hj => ?_, fun j => ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨div_nonneg hh (pos j hj).le, (div_le_iff₀ (pos j hj)).2 (by linarith)⟩
    · exact ⟨le_rfl, hc⟩
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp at h2 ⊢; exact le_antisymm hh h2
    · exact mul_div_cancel₀ _ (pos j hj).ne'
  · by_cases hS : j ∈ S
    · simp only [hS, if_true]; exact (le_div_iff₀ (pos j hS)).2 (by linarith)
    · simp [hS] at hj
  · by_cases hS : j ∈ S
    · simp [hS, div_pos_iff_of_pos_right (pos j hS)]
    · simp [hS]

end General

theorem ceil_le_card {k : ℕ} {c h : ℚ} (hc : 0 < c) {x : Fin k → ℚ} (hx : x ∈ Shares k c h) :
    ⌈h / c⌉₊ ≤ (Finset.univ.filter fun j => 0 < x j).card := by
  rw [Nat.ceil_le, div_le_iff₀ hc]
  exact (card_contributors_bounds hx fun _ => le_of_lt).2

theorem exists_shares_on {k : ℕ} {c h : ℚ} (hc : 0 < c) (hh : 0 ≤ h) {S : Finset (Fin k)}
    (hS : S.card = ⌈h / c⌉₊) : ∃ x ∈ Shares k c h, ∀ j ∉ S, x j = 0 := by
  obtain ⟨x, hx, -, h0⟩ := equal_shares (a := 0) hc.le hh (S := S) (by simpa using hh)
    (by rw [hS, ← div_le_iff₀ hc]; exact Nat.le_ceil _)
  exact ⟨x, hx, fun j hj => le_antisymm (not_lt.1 fun h => hj ((h0 j).1 h).1) (hx.1 j).1⟩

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
    (∃ x₂ ∈ Shares 3 (1/3 : ℚ) (1/3), ∃ x₃ ∈ Shares 3 (1/3 : ℚ) (2/3), ∀ j, ¬ (0 < x₂ j ∧ 0 < x₃ j)) ∧
      ∃ x₂ ∈ Shares 3 (1/3 : ℚ) (1/3), ∃ x₃ ∈ Shares 3 (1/3 : ℚ) (2/3), ∃ j, 0 < x₂ j ∧ 0 < x₃ j := by
  refine ⟨(exists_none_twice_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩
  refine ⟨![1/3, 0, 0], ⟨?_, ?_⟩, ![1/3, 1/3, 0], ⟨?_, ?_⟩, 0, ?_⟩ <;>
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ]; norm_num

end Cascade.Balance.WindowFeasibility
