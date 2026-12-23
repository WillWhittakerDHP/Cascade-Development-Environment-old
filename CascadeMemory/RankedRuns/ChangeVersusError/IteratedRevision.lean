import CascadeMemory.RankedRuns.ChangeVersusError.OtherUpdates

/-!
# Change against error when the latest report is always accepted

Conditionalizing a ranking of runs on one report after another, as in Spohn's theory, makes the last report true in
every best run, if its content can hold and its firmness is not `0`. If the law alone allows the first of two reports
to be true and to be false at no cost, and some run of finite rank makes the second true, the best runs are then those
of the ranked model whose later report is infallible: change competes only with error in the earlier report. Katsuno and
Mendelzon's update never declares a report false, so it shares no run with the ranked model whenever some report must
be false there.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

theorem minimisers_conditionalize {E : Type*} (κ : E → ℕ∞) {A : Set E} (hA : A.Nonempty) {m : ℕ∞} (hm : m ≠ 0) :
    {x | ∀ y, conditionalize κ A m x ≤ conditionalize κ A m y} = {x ∈ A | ∀ y ∈ A, κ x ≤ κ y} := by
  have h0 {x : E} : conditionalize κ A m x = 0 ↔ x ∈ A ∧ ∀ y ∈ A, κ x ≤ κ y := by
    by_cases hx : x ∈ A <;> simp [conditionalize, hx, hm, tsub_eq_zero_iff_le]
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf κ wellFounded_lt).has_min A hA
  have ha0 := h0.2 ⟨ha, fun y hy => not_lt.1 (hmin y hy)⟩
  ext x
  exact ⟨fun h => h0.1 (nonpos_iff_eq_zero.1 ((h a).trans ha0.le)), fun h y => (h0.2 h).le.trans zero_le⟩

/-- The best runs after revising by `ρ` with firmness `ρ.e` and then by `ρ'`, with any firmness but `0`. -/
theorem minimisers_conditionalize_two (c : Law W n) (ρ ρ' : Report W n) {m : ℕ∞} (hm : m ≠ 0)
    (h1 : ∃ h, h ρ.t ∈ ρ.φ ∧ stepCost c h = 0) (h2 : ∃ h, h ρ.t ∉ ρ.φ ∧ stepCost c h = 0)
    (h3 : ∃ h, h ρ'.t ∈ ρ'.φ ∧ rankSeq c [ρ] h < ⊤) :
    {h | ∀ h', conditionalize (conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e) {h | h ρ'.t ∈ ρ'.φ} m h ≤
      conditionalize (conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e) {h | h ρ'.t ∈ ρ'.φ} m h'} =
      bestRec c [ρ] ρ' := by
  have hz {S : Run W n → Prop} (h : ∃ h, S h ∧ stepCost c h = 0) : ⨅ (h) (_ : S h), stepCost c h = 0 :=
    let ⟨h, hS, h0⟩ := h; nonpos_iff_eq_zero.1 ((iInf₂_le h hS).trans h0.le)
  have hc : conditionalize (stepCost c) {h | h ρ.t ∈ ρ.φ} ρ.e = rankSeq c [ρ] := by
    funext h
    by_cases hh : h ρ.t ∈ ρ.φ <;>
      simp [conditionalize, rankSeq, pen, hh, hz h1, hz h2, add_comm]
  have hr (h : Run W n) : rankRec c [ρ] ρ' h = open Classical in if h ρ'.t ∈ ρ'.φ then rankSeq c [ρ] h else ⊤ := by
    rw [rankRec, rankSeq_append]; by_cases hh : h ρ'.t ∈ ρ'.φ <;> simp [pen, hh]
  obtain ⟨a, ha, hat⟩ := h3
  rw [hc, minimisers_conditionalize _ ⟨a, ha⟩ hm]
  ext h
  simp only [bestRec, hr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, H⟩ y
    rw [if_pos hh]; split_ifs with hy
    exacts [H y hy, le_top]
  · intro H
    have hh : h ρ'.t ∈ ρ'.φ := by
      by_contra hh
      have := H a
      rw [if_neg hh, if_pos ha] at this
      exact this.not_gt hat
    exact ⟨hh, fun y hy => by simpa [hh, show y ρ'.t ∈ ρ'.φ from hy] using H y⟩

theorem disjoint_latestChange_best [Fintype J] {c : Law W n} {r : J → Report W n}
    (H : ¬ ∃ h, MostPlausible c r h ∅) : Disjoint (latestChange c r) (best c r) :=
  Set.disjoint_left.2 fun h h1 h2 => H ⟨h, mostPlausible_iff.2 ⟨(violated_eq_empty_iff.2 h1.1).symm, h2⟩⟩

end Cascade.RankedRuns
