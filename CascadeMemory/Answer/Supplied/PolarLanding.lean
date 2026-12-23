import CascadeMemory.Organization.Rival.PossibleAnswers.SupplierLaws

/-!
# A witness, inside release 1.0.1, against one sentence of the `SuppliedLanding` module header

The header says the listed-organizations setting "has the same verdict for every selection of
premises …, and so does the polar setting at the base organization (`polar_landing`)".
`polar_landing` is stated only at `Premises.full`.  The polar input `inputOrg P baseOrg` does not
read the three law premises (`perspA`, `lawA`, `perspB`): those restrict the declared family of
suppliers, not the input (`inputOrg_ignores_laws`, for all eight selections).  So deleting a law leaves
the polar verdict at *determined yes* while the family's verdict becomes open (`drop_perspA`).
-/

namespace Cascade.Answer.Supplied.PolarLanding
open Cascade Cascade.Examples.SuppliedLanding Cascade.Organization.Rival.PossibleAnswers.SupplierLaws

theorem inputOrg_ignores_laws (a l b : Bool) :
    inputOrg (laws a l b) baseOrg = inputOrg Premises.full baseOrg := rfl

theorem polar_vs_family_perspA :
    semanticAnswer (inputOrg { Premises.full with perspA := false } baseOrg) qLand =
        .determined .yes ∧
      LandingOpen { Premises.full with perspA := false } :=
  ⟨(congrArg (semanticAnswer · qLand) (inputOrg_ignores_laws false true true)).trans polar_landing,
    drop_perspA⟩

end Cascade.Answer.Supplied.PolarLanding
