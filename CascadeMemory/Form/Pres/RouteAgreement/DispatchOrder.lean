import CascadeMemory.Form.Pres.RouteAgreement.Senses

/-!
# The order of a registry can decide which answer is given

Whether a dispatcher answers does not depend on the order of its routes (`Cascade.Answer.dispatch_answered_perm`).
Which answer it gives can, when the correctness relation admits several answers to one question; functionality is
the hypothesis of `Cascade.Answer.answers_agree` that excludes this.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres.RouteAgreement

open Cascade.Answer

theorem dispatch_answer_depends_on_order :
    dispatch (fun _ => none) [r0, rSelf] 1 = .answered 0 () ∧
      dispatch (fun _ => none) [rSelf, r0] 1 = .answered 1 () := ⟨rfl, rfl⟩

end Cascade.Form.Pres.RouteAgreement
