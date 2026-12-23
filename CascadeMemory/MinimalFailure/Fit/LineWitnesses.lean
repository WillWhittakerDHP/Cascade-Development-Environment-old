import CascadeMemory.MinimalFailure.Fit.RateLines

/-!
# Line constraints with and without repeated lines

Lines in the plane of rate and offset have witness size 3, repeated or not, so minimal failures under `m` hypotheses have
at most `3m` rounds.  When the lines of each hypothesis are pairwise distinct the bound is `max 3 m`
(`lines_minFail_card_le`), and it is attained for every `m ≥ 1`.  Distinctness cannot be dropped: with repeated lines
`m + 1` rounds can form a minimal failure for every `m ≥ 1`, and four can for `m = 2` (`rateDup_exceeds`).
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P K : Type*} [Field K]

theorem lines_helly [DecidableEq ι] (a : ι → P → K) (b : ι → K) (p : P) : HellyWitness (lineC a b) p 3 := by
  intro S hS
  by_contra! h
  obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
  · exact hS ⟨0, by simp⟩
  have h3 : ∀ j ∈ S, ∀ k ∈ S, PFits (lineC a b) p {i, j, k} := fun j hj k hk =>
    h _ (by simp [insert_subset_iff, hi, hj, hk]) card_le_three
  by_cases hd : ∀ j ∈ S, a j p = a i p
  · obtain ⟨x, hx⟩ := h3 i hi i hi
    refine hS ⟨x, fun j hj => ?_⟩
    obtain ⟨y, hy⟩ := h3 j hj j hj
    have hxi := hx i (by simp); have hyi := hy i (by simp); have hyj := hy j (by simp)
    simp only [lineC, Set.mem_setOf_eq, hd j hj] at *
    linear_combination hxi - hyi + hyj
  · push Not at hd
    obtain ⟨j, hj, hd⟩ := hd
    obtain ⟨x, hx⟩ := h3 j hj j hj
    refine hS ⟨x, fun k hk => ?_⟩
    obtain ⟨y, hy⟩ := h3 j hj k hk
    have hxi := hx i (by simp); have hxj := hx j (by simp)
    have hyi := hy i (by simp); have hyj := hy j (by simp)
    simp only [lineC, Set.mem_setOf_eq] at hxi hxj hyi hyj
    have h1 : x.1 = y.1 := mul_right_cancel₀ (sub_ne_zero.2 hd) (by linear_combination hxj - hxi - hyj + hyi)
    have : x = y := Prod.ext h1 (by rw [hxi, hyi, h1])
    exact this ▸ hy k (by simp)

theorem lines_sharp [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (a : Fin (max 3 m) → Fin m → K) (b : Fin (max 3 m) → K), b.Injective ∧ MinFail (lineC a b) univ := by
  -- Under `p` every round but `p` passes through `(1, 0)`.
  refine ⟨fun i p => if i.1 = p then -1 else i.1, fun i => i.1, fun i j h => Fin.ext (by simpa using h), ?_, ?_⟩
  · rintro ⟨p, x, hx⟩
    have hx (i : ℕ) (hi : i < max 3 m) : x.2 = i - x.1 * if i = p then -1 else i := hx ⟨i, hi⟩ (mem_univ _)
    -- Two other rounds force `x = (1, 0)`, which round `p` misses.
    have key (i j : ℕ) (hi : i < 3) (hj : j < 3) (hip : i ≠ p) (hjp : j ≠ p) (hij : i ≠ j) : False := by
      have h1 := hx i (by omega); have h2 := hx j (by omega); have h3 := hx p (by omega)
      rw [if_neg hip] at h1
      rw [if_neg hjp] at h2
      rw [if_pos rfl] at h3
      have hx1 : x.1 = 1 := mul_right_cancel₀ (sub_ne_zero.2 (Nat.cast_injective.ne hij : (i : K) ≠ j))
        (by linear_combination h2 - h1)
      rw [hx1] at h1 h3
      exact Nat.cast_add_one_ne_zero (R := K) p (by linear_combination h1 - h3)
    by_cases h0 : p.1 = 0
    · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h1 : p.1 = 1
    · exact key 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨r, hr⟩ -
    by_cases hrm : r < m
    · refine ⟨⟨r, hrm⟩, (1, 0), fun i hi => ?_⟩
      have : i.1 ≠ r := fun h => by simp [Fin.ext_iff, h] at hi
      simp [lineC, this]
    · refine ⟨⟨0, hm⟩, if r = 1 then (2 / 3, 2 / 3) else (1 / 2, 1 / 2), fun ⟨i, hi⟩ hir => ?_⟩
      have hr3 : r = 1 ∨ r = 2 := by omega
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      obtain rfl | rfl := hr3 <;> obtain rfl | rfl | rfl := hi3 <;> simp [lineC] at hir ⊢ <;> norm_num

theorem lines_repeated_minFail [DecidableEq P] [Fintype P] [Nonempty P] :
    ∃ (a : Option P → P → K) (b : Option P → K), MinFail (lineC a b) univ := by
  refine ⟨fun i p => if i = none ∨ i = some p then 1 else 0, fun i => if i = none then 1 else 0, ?_, ?_⟩
  · rintro ⟨p, x, hx⟩
    have h0 := hx none (mem_univ _)
    have h1 := hx (some p) (mem_univ _)
    simp [lineC] at h0 h1
    simp [h0] at h1
  · rintro (_ | p) -
    · exact ⟨Classical.arbitrary P, 0, fun i hi => by cases i <;> simp_all [lineC]⟩
    · exact ⟨p, (1, 0), fun i hi => by cases i <;> simp_all [lineC]⟩

end Cascade.MinimalFailure
