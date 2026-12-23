import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent

/-!
# What a common value cannot carry

On `E2` every compatible interface, however fine, leaves both answers open at a reading that settles the
answer.  No condition on the realized inside values and readings alone decides whether an interface keeps later
verdicts: only the admitted pairs can.  On `E3` the constant interface already fails with no evidence, so `E3` does not isolate the splitting
of a component.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

open Organization.Correspondence.Wholes (Pres1)

theorem E2_field_gap_of_pres1 {V : Type*} {I J : Fin 2 → V} (hc : Pres1 E2 I J) :
    FieldAt E2 id 1 = {1} ∧ IfaceField E2 I id (J 1) = Set.univ := by
  have h00 : E2 0 0 := by unfold E2; decide
  have h10 : E2 1 0 := by unfold E2; decide
  have h11 : E2 1 1 := by unfold E2; decide
  have h01 : ¬ E2 0 1 := by unfold E2; decide
  constructor
  · ext b; fin_cases b <;> simp [FieldAt, h01, h11]
  · refine Set.eq_univ_of_forall fun b => ?_
    fin_cases b
    · exact ⟨0, 0, h00, (hc _ _ h00).trans ((hc _ _ h10).symm.trans (hc _ _ h11)), rfl⟩
    · exact ⟨1, 1, h11, hc _ _ h11, rfl⟩

/-- The diagonal and the full square realize the same inside values and readings. -/
theorem no_range_criterion_for_stableDescent :
    ¬ ∃ C : Set (Fin 2) → Set (Fin 2) → Prop, ∀ R : Fin 2 → Fin 2 → Prop,
      (∀ q : Fin 2 → Fin 2, DescentStable R (fun _ => ()) q) ↔ C {x | ∃ y, R x y} {y | ∃ x, R x y} := by
  rintro ⟨C, hC⟩
  have hfull := (hC fun _ _ => True).1 ((descent_all_targets_iff_fiberFerrers _ _).2
    fun _ _ _ _ _ _ _ => Or.inl trivial)
  refine E1_not_stableDescent ((hC E1).2 ?_ id)
  simpa [E1] using hfull

theorem E3_fails_unrestricted :
    ¬ RetainsComp E3 (fun _ => ()) ∧
      ∃ q : Fin 3 → Bool, ExtDet E3 q ∧ ¬ IfaceDet E3 (fun _ => ()) q := by
  refine ⟨fun h => ?_, fun x => x = 2, by unfold ExtDet; decide, fun h => ?_⟩
  · have := comp_invariant (Sum.elim (· = 2) (· = 3)) (by simp only [Sum.elim_inl, Sum.elim_inr]; decide)
      (h 0 2 0 3 (by decide) (by decide) rfl)
    simp at this
  · exact absurd (h 0 2 0 3 (by decide) (by decide) rfl) (by decide)

end Cascade.Inquiry.EvidenceRestriction.StableDescent
