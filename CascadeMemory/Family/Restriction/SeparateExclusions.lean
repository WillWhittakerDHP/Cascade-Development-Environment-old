import Cascade.Family

/-!
# Reporting what a law excludes and what evidence excludes

An answer that lists separately the values excluded by a law, those excluded by the evidence and those that remain leaves
none out exactly when every value compatible with each is compatible with both (`separate_exclusions_iff`).  Otherwise it
needs a fourth entry, for the values that only law and evidence together exclude (`excluded_only_together`).

What one exclusion is owed to can be sorted by where its supports lie.  Split a finite catalogue of premises into laws and
records.  The laws alone exclude exactly when some support lies inside the laws, and likewise for the records
(`Cascade.Support.recorded_iff_support`).  So an exclusion is owed to the laws only, to the records only, to either, when
both parts contain a support (different ones, unless the empty set is the support), or to both jointly, when neither does:
then every support contains a law and a record.
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

variable {M A : Type}

theorem separate_exclusions_iff (Γ : Set M) (law evidence : M → Prop) (q : M → A) :
    Field Γ q = (Field Γ q \ Field (restrict Γ law) q) ∪ (Field Γ q \ Field (restrict Γ evidence) q) ∪
        Field (restrict (restrict Γ law) evidence) q ↔
      Field (restrict Γ law) q ∩ Field (restrict Γ evidence) q ⊆ Field (restrict (restrict Γ law) evidence) q := by
  have h1 := restrict_field_sub Γ law q
  have h2 := (restrict_field_sub (restrict Γ law) evidence q).trans h1
  rw [← Set.diff_inter]
  constructor
  · rintro h a ha
    exact (h.subset (h1 ha.1)).resolve_left fun h => h.2 ha
  · intro h
    refine Set.Subset.antisymm (fun a ha => ?_) (Set.union_subset Set.sdiff_subset h2)
    exact (em _).symm.imp (⟨ha, ·⟩) (h ·)

/-- By law the two components are equal, and the evidence is that the first is `true`.  Each alone leaves both values of
the second open. -/
theorem excluded_only_together :
    let law : Bool × Bool → Prop := fun m => m.1 = m.2
    let evidence : Bool × Bool → Prop := fun m => m.1 = true
    Field (restrict Set.univ law) Prod.snd = Set.univ ∧ Field (restrict Set.univ evidence) Prod.snd = Set.univ ∧
      Field (restrict (restrict Set.univ law) evidence) Prod.snd = {true} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext b <;> simp [Field, restrict]

end Cascade.Family.Restriction
