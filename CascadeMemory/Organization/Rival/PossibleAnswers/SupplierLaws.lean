import Cascade.Examples.SuppliedLanding

/-! RR-09. Hold the six report/input premises in place and vary all three supplier laws. -/
namespace Cascade.Organization.Rival.PossibleAnswers.SupplierLaws
open Cascade Cascade.Reference Cascade.Examples.SuppliedLanding

/-- The full premises with each of the three laws on classifications kept or deleted.  A law restricts which
organizations are admitted and changes none of them, so whether a law premise is essential is relative to the family
it restricts: over the family deleting any one of them reopens the landing, while a verdict read from one
organization chosen without regard to the laws, such as `baseOrg`, is the same under all eight selections
(`base_agrees_iff`).  A member that depends on the laws, such as the upper end, can register them. -/
def laws (a l b : Bool) : Premises :=
  { Premises.full with perspA := a, lawA := l, perspB := b }

theorem fixed_and_family (a l b : Bool) :
    semanticAnswer (inputOrg (laws a l b) baseOrg) qLand = .determined .yes ∧
    semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand =
      (if a && l && b then .determined .yes else .underdetermined ⟨true,true,false⟩) ∧
    semanticAnswerA (upper (laws a l b)).toAtoms (input (laws a l b)) qLand =
      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand := by
  refine ⟨polar_landing, ?_, union_agrees _⟩
  rw [verdict]
  cases a <;> cases l <;> cases b <;> rfl

theorem base_agrees_iff (a l b : Bool) :
    (semanticAnswer (inputOrg (laws a l b) baseOrg) qLand =
      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand) ↔
    a = true ∧ l = true ∧ b = true := by
  rw [(fixed_and_family a l b).1, (fixed_and_family a l b).2.1]
  cases a <;> cases l <;> cases b <;> decide

end Cascade.Organization.Rival.PossibleAnswers.SupplierLaws
