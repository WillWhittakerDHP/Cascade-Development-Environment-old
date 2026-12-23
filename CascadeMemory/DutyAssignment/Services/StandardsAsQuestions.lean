import CascadeMemory.DutyAssignment.Services.SeparationSources
import CascadeMemory.DutyAssignment.Services.WarrantedComparison
import CascadeMemory.Inquiry.Acceptance.Authority

/-!
# A standard read as a question about the cases left open

Let each admitted history give a pair to compare.  That a standard is met is possible iff some history meets it, and
warranted iff there is a history and all meet it (`warranted_image_iff`).

On installed capacity and one figure a requirement and a claim are settled by the same evidence
(`requirementInstalled_settled_iff`).  Let `D` be the histories that miss the figure and `K` those that a grant
relieves. What is owed and the claim that the figure is missed have the same answers on all evidence iff `D` and `K`
are disjoint (`owed_reads_as_breach_iff`).  A clearance of 4 short of a figure of 5 is not owed under a grant for 4
and is owed under none; with no grant, what is owed is exactly that the figure is missed
(`one_clearance_three_standards`).

No pair meets all of a family of standards iff every nonempty evidence warrants a breach of their conjunction
(`conflicting_standards_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services

open Cascade.Answer Inquiry.Acceptance

namespace WarrantedComparison

theorem warranted_image_iff {M S I : Type} (Γ : Set M) (f : M → S × I) (C : Set (S × I)) :
    ((f '' Γ ∩ C).Nonempty ↔ ∃ m ∈ Γ, f m ∈ C) ∧
      (WarrantedConformance (f '' Γ) C ↔ Field.Determined Γ (f · ∈ C) True) ∧
      (WarrantedViolation (f '' Γ) C ↔ Field.Determined Γ (f · ∈ C) False) := by
  refine ⟨by simp [Set.Nonempty], ?_, ?_⟩
  · simp [WarrantedConformance, Field.Determined, Set.subset_def]
  · simp [WarrantedViolation, Field.Determined, Set.eq_empty_iff_forall_notMem]

theorem conflicting_standards_iff {ι S I : Type} (C : ι → Set (S × I)) :
    (∀ J : Set (S × I), J.Nonempty → WarrantedViolation J (⋂ i, C i)) ↔ ⋂ i, C i = ∅ := by
  refine ⟨fun h => ?_, fun h J hJ => ⟨hJ, by rw [h, Set.inter_empty]⟩⟩
  by_contra hne
  have := (h _ (Set.nonempty_iff_ne_empty.2 hne)).2
  exact hne (by rwa [Set.inter_self] at this)

end WarrantedComparison

theorem PumpDuties.Readings.requirementInstalled_settled_iff (Γ : Set Hist) :
    (Field.Determined Γ asRequirementInstalled (some .met) ↔ Field.Determined Γ asClaim true) ∧
      (Field.Determined Γ asRequirementInstalled (some .breached) ↔ Field.Determined Γ asClaim false) ∧
      (Field.Underdetermined Γ asRequirementInstalled ↔ Field.Underdetermined Γ asClaim) := by
  have h (x y : Hist) : asRequirementInstalled x = asRequirementInstalled y ↔ asClaim x = asClaim y := by
    by_cases hx : κ ≤ cap x <;> by_cases hy : κ ≤ cap y <;> simp [asRequirementInstalled, asClaim, hx, hy]
  exact ⟨by simp [Field.Determined, asRequirementInstalled, asClaim],
    by simp [Field.Determined, asRequirementInstalled, asClaim], by simp only [Field.Underdetermined, ne_eq, h]⟩

theorem owed_reads_as_breach_iff {M : Type} (D K : Set M) :
    (∀ J : Set M, Field J (owed D K) = Field J (· ∈ D)) ↔ Disjoint D K := by
  rw [Set.disjoint_left]
  refine ⟨fun h x hD hK => ?_, fun h J => Field.congr fun x _ => propext ⟨And.left, fun hD => ⟨hD, h hD⟩⟩⟩
  have := h {x}
  simp [Answer.Field, owed, hD, hK] at this

theorem one_clearance_three_standards :
    let short : Set ℚ := Set.Iio 5
    ¬ owed short {4} 4 ∧ owed short ∅ 4 ∧ ∀ x, owed short ∅ x ↔ ¬ 5 ≤ x := by
  norm_num [owed]

end Cascade.DutyAssignment.Services
