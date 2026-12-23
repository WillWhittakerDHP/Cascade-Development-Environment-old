import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# What adding a fixed penalty per report is not

Spohn's conditionalization of a ranking depends on the order of the reports, where fixed penalties do not. The
best runs after some reports do not determine the best runs after the next one. Taking the cheapest change at
each step can select other runs than the least total cost; the runs whose step costs are least in the
lexicographic order, earliest step first, are among those it selects.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

/-- Spohn's conditionalization of the ranking `κ` on `A` with firmness `m`: the ranks within `A` are shifted to
start at `0` and those outside `A` to start at `m`. It is meant for `A` and its complement both of finite rank. -/
noncomputable def conditionalize (κ : W → ℕ∞) (A : Set W) (m : ℕ∞) (w : W) : ℕ∞ :=
  open Classical in if w ∈ A then κ w - ⨅ a ∈ A, κ a else m + (κ w - ⨅ a ∈ Aᶜ, κ a)

theorem conditionalize_order_dependent :
    conditionalize (conditionalize (0 : Bool → ℕ∞) {true} 1) {false} 2 = (fun w => if w then 2 else 0) ∧
      conditionalize (conditionalize (0 : Bool → ℕ∞) {false} 2) {true} 1 = fun w => if w then 0 else 1 := by
  constructor <;> funext w <;> cases w <;> simp [conditionalize]

/-- Two histories of reports with the same best run and different present attributions after one more report. -/
theorem bestSeq_not_sufficient :
    let c : RankedRuns.Law (Fin 3) 0 := fun i => i.elim0
    let ρ (A : Set (Fin 3)) (e : ℕ∞) : RankedRuns.Report (Fin 3) 0 := ⟨0, A, e⟩
    bestSeq c [ρ {0} 1, ρ {0, 1} 1] = bestSeq c [ρ {0} 1, ρ {0, 2} 1] ∧
      presentSeq c [ρ {0} 1, ρ {0, 1} 1, ρ {1, 2} ⊤] = {1} ∧
      presentSeq c [ρ {0} 1, ρ {0, 2} 1, ρ {1, 2} ⊤] = {2} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;>
    simp only [presentSeq, bestSeq, rankSeq, stepCost, pen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.univ_eq_empty, Finset.sum_empty, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_insert_iff] <;> revert w <;> decide

/-- The runs that make every report true and at each step move to a state that is cheapest to reach from the
present one among the states allowed by the reports about the next time. Reports are never wrong, each state is
updated on its own whatever the other states cost, and no step is chosen for the sake of a later one. When staying
costs strictly less than any move, this is Katsuno and Mendelzon's update, repeated along the run; where a move is
as cheap as staying, a state can change though the reports already hold of it. -/
def latestChange (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) : Set (Run W n) :=
  {h | (∀ j, h (r j).t ∈ (r j).φ) ∧ ∀ i w, (∀ j, (r j).t = Fin.succ i → w ∈ (r j).φ) →
    c i (h i.castSucc) (h i.succ) ≤ c i (h i.castSucc) w}

theorem mem_latestChange_of_lex_le {c : RankedRuns.Law W n} {r : J → RankedRuns.Report W n} {h : Run W n}
    (hr : ∀ j, h (r j).t ∈ (r j).φ) (hh : ∀ h' : Run W n, (∀ j, h' (r j).t ∈ (r j).φ) →
      toLex (fun i => c i (h i.castSucc) (h i.succ)) ≤ toLex fun i => c i (h' i.castSucc) (h' i.succ)) :
    h ∈ latestChange c r := by
  refine ⟨hr, fun i w hw => le_of_not_gt fun hlt => (hh (Function.update h i.succ w) fun j => ?_).not_gt ?_⟩
  · by_cases hj : (r j).t = i.succ
    · rw [hj, Function.update_self]; exact hw j hj
    · rw [Function.update_of_ne hj]; exact hr j
  · refine ⟨i, fun k hk => ?_, ?_⟩
    · have h1 : k.castSucc ≠ i.succ := (Fin.castSucc_lt_succ_iff.2 hk.le).ne
      have h2 : k.succ ≠ i.succ := (Fin.succ_lt_succ_iff.2 hk).ne
      simp [Function.update_of_ne h1, Function.update_of_ne h2]
    · have h1 : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
      simpa [Function.update_of_ne h1] using hlt

theorem latestChange_ne_best :
    let c : RankedRuns.Law (Fin 3) 2 := fun _ a b => if a = b then 0 else if a = 0 ∧ b = 2 then 5 else 1
    let r : Bool → RankedRuns.Report (Fin 3) 2 := fun b => if b then ⟨2, {2}, ⊤⟩ else ⟨0, {0}, ⊤⟩
    best c r = {![0, 1, 2]} ∧ latestChange c r = {![0, 0, 2]} := by
  constructor <;> ext h
  · simp only [best, rank, stepCost, pen, Fintype.sum_bool, Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      if_true, Bool.false_eq_true, if_false]
    revert h; decide
  · simp only [latestChange, Bool.forall_bool, Fin.forall_fin_two, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      if_true, Bool.false_eq_true, if_false]
    revert h; decide

end Cascade.RankedRuns
