import CascadeMemory.RankedRuns.ChangeVersusError.Diagnosis
import CascadeMemory.Withdrawal.Exclusion

/-!
# Conflicts among reports and steps, and which kind of diagnosis is least

Read each component as a description of a run: "report `j` holds" or "the subject does not change at step `i`". The
weak diagnoses are the sets of descriptions that meet every minimal set of descriptions no run satisfies together, so
that withdrawing them restores consistency. Under a change-only law the most plausible runs are those whose abnormal
set weighs least among such sets (`best_iff_minWeak`), and whether some of them belongs to a given kind, say changes
at some step, is a comparison of the least weights of diagnoses of that kind and of the others.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Diagnosis

open Support

theorem isWeakDiagnosis_iff_meets_supports {W J : Type} [Fintype J] {n : ℕ} (r : J → Report W n)
    (Δ : Finset (J ⊕ Fin n)) :
    IsWeakDiagnosis r Δ ↔ ∀ S, IsSupport Set.univ (fun x (h : Run W n) => x ∉ abnormal r h) id Set.univ Set.univ S →
      (S ∩ ↑Δ).Nonempty := by
  classical
  have key := Withdrawal.exclusion_dies_iff (base := Set.univ) (prem := fun x (h : Run W n) => x ∉ abnormal r h)
    (q := id) (X := Set.univ) (Withdrawal.minComplete_of_finite _ Set.finite_univ) ↑Δ
  rw [← key]
  simp only [Excludes, fam, IsWeakDiagnosis, Finset.subset_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_sdiff, Finset.mem_coe, not_true, imp_false, not_forall, not_not]
  exact exists_congr fun h => by push Not; exact forall_congr' fun x => not_imp_not.symm

variable {W J : Type*} [Fintype J] {n : ℕ} {c : Law W n} {s : Fin n → ℕ∞} {r : J → Report W n}

/-- With `D` the diagnoses containing a step, mixed ones included, this decides whether a most plausible run changes;
with `D` those containing no report, whether one keeps every report. Applied to the complement of `D`, it decides
whether every most plausible run is of the kind `D`. -/
theorem exists_mostPlausible_abnormal_mem_iff (hc : ChangeOnly c s) (D : Set (Finset (J ⊕ Fin n))) :
    (∃ h F, MostPlausible c r h F ∧ abnormal r h ∈ D) ↔
      ∃ Δ ∈ D, IsDiagnosis r Δ ∧ ∀ Δ' ∉ D, IsDiagnosis r Δ' → weight r s Δ ≤ weight r s Δ' := by
  simp only [mostPlausible_iff_minDiagnosis hc]
  constructor
  · rintro ⟨h, F, ⟨-, hm⟩, hD⟩
    exact ⟨_, hD, hm.1, fun Δ' _ => hm.2 Δ'⟩
  · rintro ⟨Δ, hD, hΔ, hle⟩
    obtain ⟨Δ₀, ⟨h₀, h, rfl⟩, hmin⟩ := (InvImage.wf (weight r s) wellFounded_lt).has_min
      {Δ | Δ ∈ D ∧ IsDiagnosis r Δ} ⟨Δ, hD, hΔ⟩
    refine ⟨h, _, ⟨rfl, ⟨h, rfl⟩, fun Δ' hΔ' => ?_⟩, h₀⟩
    by_cases hD' : Δ' ∈ D
    · exact not_lt.1 (hmin Δ' ⟨hD', hΔ'⟩)
    · exact (not_lt.1 (hmin Δ ⟨hD, hΔ⟩)).trans (hle Δ' hD' hΔ')

/-- Open at time `0`, shut at time `2`: a change at either step is most plausible, so the date of the report that
reveals a change is not the date of the change. -/
theorem change_date_open :
    best (fun _ a b => if a = b then 0 else 1 : Law Bool 2)
      (fun b : Bool => if b then ⟨2, {false}, 2⟩ else ⟨0, {true}, 2⟩) =
      {![true, false, false], ![true, true, false]} := by
  ext h
  simp only [best, rank, stepCost, pen, Fintype.sum_bool, Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_insert_iff, if_true, Bool.false_eq_true, if_false]
  revert h; decide

end Cascade.RankedRuns.Diagnosis
