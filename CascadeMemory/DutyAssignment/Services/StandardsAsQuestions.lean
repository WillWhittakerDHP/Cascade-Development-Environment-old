import CascadeMemory.DutyAssignment.Services.SeparationSources
import CascadeMemory.DutyAssignment.Services.WarrantedComparison
import CascadeMemory.Inquiry.Acceptance.Authority

/-!
# A standard read as a question about the cases left open

Let each admitted history give a pair to compare.  That a standard is met is possible iff some history meets it, and
warranted iff there is a history and all meet it; so also when the pair is two observers' findings and the standard that
they report the same condition, or a physical account beside the guidance that applies to it (`warranted_image_iff`).

On one coordinate and one figure a requirement and a claim are settled by the same evidence
(`requirementInstalled_settled_iff`).  Force shows in what else can change the answer: a grant relieves a requirement
and makes no claim true, and the two answer alike on all evidence iff no breach is excused
(`owed_reads_as_breach_iff`). One clearance short of the same figure in a code, in a manufacturer's limit and in a
physical criterion is then one measurement under three questions.  A grant changes the answer to the first.  The
limit, with no grant, and the physical criterion differ in force but agree at every clearance; they would part only if
a grant relieved the limit (`one_clearance_three_standards`).  A deviation accepted toward one requirement, purpose or
consumer is still owed toward every other that it breaches without a grant (`Inquiry.Acceptance.owedAny`).

Standards are supplied beside the evidence and can conflict.  No pair meets them all iff every nonempty evidence
warrants a breach of their conjunction (`conflicting_standards_iff`): such a verdict shows the conflict and no defect
in the work. Which standard gives way is supplied too.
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

/-- `x ∈ D` is the claim that the figure is missed, `owed D K x` what the requirement asks under the grant `K`. -/
theorem owed_reads_as_breach_iff {M : Type} (D K : Set M) :
    (∀ J : Set M, Field J (owed D K) = Field J (· ∈ D)) ↔ Disjoint D K := by
  rw [Set.disjoint_left]
  refine ⟨fun h x hD hK => ?_, fun h J => Field.congr fun x _ => propext ⟨And.left, fun hD => ⟨hD, h hD⟩⟩⟩
  have := h {x}
  simp [Answer.Field, owed, hD, hK] at this

/-- The measured clearance is 4 and each figure is 5.  The code's authority has accepted 4; the manufacturer has not. -/
theorem one_clearance_three_standards :
    let short : Set ℚ := Set.Iio 5
    ¬ owed short {4} 4 ∧ owed short ∅ 4 ∧ ∀ x, owed short ∅ x ↔ ¬ 5 ≤ x := by
  norm_num [owed]

end Cascade.DutyAssignment.Services
