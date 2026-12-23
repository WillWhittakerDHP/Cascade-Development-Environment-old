import CascadeMemory.Inquiry.Acceptance.Revocation

/-!
# When the validity of an act is well defined

The authority for an act may read a predicate that the act itself changes.  Validity is then a proposition `v` with
`v ↔ f v`, and `validity_iff` says when that equation has one solution, none, or two.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

theorem validity_iff (f : Prop → Prop) :
    ((∃! v, v ↔ f v) ↔ (f True ↔ f False)) ∧
    ((∀ v, ¬ (v ↔ f v)) ↔ ¬ f True ∧ f False) ∧
    ((∀ v, v ↔ f v) ↔ f True ∧ ¬ f False) := by
  simp only [ExistsUnique, Prop.forall, Prop.exists]
  by_cases h : f True <;> by_cases h' : f False <;> simp [h, h']

end Cascade.Inquiry.Acceptance
