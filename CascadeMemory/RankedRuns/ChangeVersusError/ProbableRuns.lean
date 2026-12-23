import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Change and error under a probability over runs

A ranking takes the cheapest run; a probability adds over runs. When every lawful change is equally likely, the
total weight of a set of runs is fixed by how many of them make each number of changes. Take two states,
equally likely at first, that change with chance `ε` at each step, `0 < ε < 1 / 2`, a report "open at first" that is
wrong with chance `p`, and a certain report "shut at last". The one most probable run declares the first report false
iff `ε < p`, for any number of steps but none, while the total probability of "open at first" grows with that number.
The two answers disagree iff `ε < p` and `(1 - 2 * ε) ^ n < 1 - 2 * p`.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

open Finset

/-- Weight of a run whose steps are independent: `σ` for staying and `ε` for a change. -/
def chainWeight {W : Type*} [DecidableEq W] {n : ℕ} (σ ε : ℝ) (h : Run W n) : ℝ :=
  ∏ i : Fin n, if h i.castSucc = h i.succ then σ else ε

/-- For `S` the lawful runs that give one answer about the past, only the number of them with each number `k` of
changes matters, where the most probable run looks only at the least such `k`. -/
theorem sum_chainWeight_eq_card {W : Type*} [DecidableEq W] {n : ℕ} (σ ε : ℝ) (S : Finset (Run W n)) :
    ∑ h ∈ S, chainWeight σ ε h = ∑ k ∈ range (n + 1),
      #{h ∈ S | #{i : Fin n | h i.castSucc ≠ h i.succ} = k} * (σ ^ (n - k) * ε ^ k) := by
  have hle (h : Run W n) : #{i : Fin n | h i.castSucc ≠ h i.succ} ≤ n := (card_le_univ _).trans (by simp)
  rw [← sum_fiberwise_of_maps_to (g := fun h : Run W n => #{i : Fin n | h i.castSucc ≠ h i.succ})
    (fun h _ => mem_range_succ_iff.2 (hle h))]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun h hh => ?_
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => h i.castSucc = h i.succ)
  rw [card_univ, Fintype.card_fin] at h1
  rw [← (mem_filter.1 hh).2, chainWeight, prod_ite, prod_const, prod_const, ← Nat.eq_sub_of_add_eq h1]

variable {n : ℕ} {ε p : ℝ}

/-- The chance that a two-state subject starting at `a` is shut after `n` steps. -/
theorem sum_chainWeight_ends (ε : ℝ) (n : ℕ) (a : Bool) :
    ∑ h : Run Bool n with h 0 = a ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h =
      (1 + (if a then -1 else 1) * (1 - 2 * ε) ^ n) / 2 := by
  induction n generalizing a with
  | zero =>
    rw [sum_filter, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    cases a <;> simp [chainWeight]
  | succ n ih =>
    have key : ∑ h : Run Bool (n + 1) with h 0 = a ∧ h (Fin.last (n + 1)) = false, chainWeight (1 - ε) ε h =
        ∑ b, (if a = b then 1 - ε else ε) *
          ∑ h : Run Bool n with h 0 = b ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h := by
      simp only [sum_filter, mul_sum]
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single a, sum_comm]
      · refine sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_eq_single (h 0) (by intro b hb; simp [hb.symm])]
        simp [Fin.consEquiv, chainWeight, Fin.prod_univ_succ, ← Fin.succ_last]
      · intro b hb; simp [Fin.consEquiv, hb]
    rw [key, Fintype.sum_bool, ih, ih]
    cases a <;> simp <;> ring

/-- A change possible at `n` steps has probability `n * ε` to first order. -/
theorem hasDerivAt_sum_chainWeight_change (n : ℕ) :
    HasDerivAt (fun ε => ∑ h : Run Bool n with h 0 = true ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h) n 0 := by
  simp only [sum_chainWeight_ends, if_true]
  convert ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).fun_pow n).const_mul (-1)).const_add 1).div_const 2
    using 1
  simp

/-- Weight of a run given a report "open at first", wrong with chance `p`, both states being equally likely at first.
The common factor `1 / 2` is left out. -/
def reportedWeight (ε p : ℝ) (h : Run Bool n) : ℝ := (if h 0 then 1 - p else p) * chainWeight (1 - ε) ε h

/-- Among the runs that end shut, "shut throughout" is the one most probable run iff `ε < p`. -/
theorem shut_mostProbable_iff (h0 : 0 < ε) (h1 : ε < 1 / 2) (hp : p ≤ 1) :
    (∀ h : Run Bool (n + 1), h (Fin.last _) = false → h ≠ (fun _ => false) →
      reportedWeight ε p h < reportedWeight (n := n + 1) ε p fun _ => false) ↔ ε < p := by
  have hs : 0 < 1 - ε := by linarith
  have hpow := pow_pos hs n
  have hc : reportedWeight (n := n + 1) ε p (fun _ => false) = p * ((1 - ε) ^ n * (1 - ε)) := by
    simp [reportedWeight, chainWeight, pow_succ]
  rw [hc]
  constructor
  · intro H
    have := H (Fin.cons true fun _ => false) (by rw [← Fin.succ_last, Fin.cons_succ]) fun h => by simpa using congrFun h 0
    simp only [reportedWeight, chainWeight, Fin.prod_univ_succ, ← Fin.succ_castSucc, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ, if_true, Bool.true_eq_false, if_false, prod_const, card_univ, Fintype.card_fin] at this
    nlinarith
  · intro hε h hl hne
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), h i.castSucc ≠ h i.succ := by
      by_contra! H
      exact hne (funext fun i => Fin.reverseInduction hl (fun i ih => (H i).trans ih) i)
    have hw : chainWeight (1 - ε) ε h ≤ ε * (1 - ε) ^ n := by
      rw [chainWeight, ← mul_prod_erase _ _ (mem_univ i), if_neg hi]
      refine mul_le_mul_of_nonneg_left ((prod_le_prod₀ (g := fun _ => 1 - ε) ?_ ?_).trans ?_) h0.le
      · intro j _; split_ifs <;> linarith
      · intro j _; split_ifs <;> linarith
      · simp
    have hq : (if h 0 then 1 - p else p) * ε < p * (1 - ε) := by split_ifs <;> nlinarith
    calc reportedWeight ε p h ≤ (if h 0 then 1 - p else p) * (ε * (1 - ε) ^ n) :=
          mul_le_mul_of_nonneg_left hw (by split_ifs <;> linarith)
      _ < _ := by nlinarith

/-- "Open at first" is the more probable answer iff `(1 - 2 * ε) ^ n < 1 - 2 * p`. With `shut_mostProbable_iff`: the
most probable run says shut and the more probable answer is open iff `ε < p` and this holds, which needs at least two
steps. At `ε = 1/10`, `p = 1/5` three steps suffice. -/
theorem open_moreProbable_iff :
    ∑ h : Run Bool n with h 0 = false ∧ h (Fin.last n) = false, reportedWeight ε p h <
      ∑ h : Run Bool n with h 0 = true ∧ h (Fin.last n) = false, reportedWeight ε p h ↔
      (1 - 2 * ε) ^ n < 1 - 2 * p := by
  have key (a : Bool) : ∑ h : Run Bool n with h 0 = a ∧ h (Fin.last n) = false, reportedWeight ε p h =
      (if a then 1 - p else p) * ((1 + (if a then -1 else 1) * (1 - 2 * ε) ^ n) / 2) := by
    rw [← sum_chainWeight_ends, mul_sum]
    exact sum_congr rfl fun h hh => by rw [reportedWeight, (mem_filter.1 hh).2.1]
  rw [key, key]
  simp only [Bool.false_eq_true, if_false, if_true]
  constructor <;> intro <;> nlinarith

end Cascade.RankedRuns
