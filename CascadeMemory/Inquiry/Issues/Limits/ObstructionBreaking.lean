import CascadeMemory.Inquiry.Issues.ObstructionBreaking

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)

/-!
# Limits of the k-witnessed hierarchy

`kWitnessed_iff` needs finitely many situations, and on finitely many the hierarchy ends at their number.
-/

namespace Cascade.Inquiry.Issues.Limits.ObstructionBreaking

open _root_.Inquiry.Resolution _root_.Organization.Incidence Issues.MentionSome Family.Expansion.Refinement
  ResidualPairs Issues.ObstructionBreaking

/-- `kWitnessed_iff` needs `Finite W`: the finite subsets of `ℕ` have no obstruction, yet are not k-witnessed for
any `k`. -/
theorem kWitnessed_iff_needs_finite (k : ℕ) :
    (∀ S, IsObstruction {s : Set ℕ | s.Finite} S → S.ncard ≤ k) ∧
      ¬ KWitnessed k {s : Set ℕ | s.Finite} := by
  refine ⟨fun S hS => (finiteSets_no_obstruction.2.2 ⟨S, hS⟩).elim, fun h => ?_⟩
  exact Set.infinite_univ (h Set.univ fun T _ hT => Set.finite_of_encard_le_coe hT)

/-- On a fixed finite type every issue is `card`-witnessed: strictness needs growing `W`. -/
theorem kWitnessed_card {W : Type} [Fintype W] (I : Issue W) : KWitnessed (Fintype.card W) I := by
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set W).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = Fintype.card W := by simp [Set.ncard_univ]

/-- The relations of the progress patterns in `Issues.ObstructionBreaking` pose genuine issues. -/
example : IsIssue (mentionSome Idg) ∧ IsIssue (mentionSome Tri) ∧ IsIssue (mentionSome Rftt) ∧
    IsIssue (mentionSome Rftf) ∧ IsIssue (mentionSome Rtriv) := by
  refine ⟨(isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, isIssue_Tri,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩⟩

end Cascade.Inquiry.Issues.Limits.ObstructionBreaking
