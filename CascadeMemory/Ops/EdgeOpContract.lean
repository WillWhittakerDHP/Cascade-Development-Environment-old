import Ops.Catalogue
import Combined.Admission
import CascadeMemory.Reference.Evaluator.BlockedRequest

/-!
# The contract of an edge operation does not keep blocked gates

`Ops.EdgeOp` asks an operation to preserve bounded routes, nothing about the gates it deletes.  The route cone meets the
contract, yet removes an edge whose gate names a description the input does not declare, while preparation reports that
description as a problem of the supplied edges (`coneOp_drops_undeclared`).  The operation's output is empty, so no
check that reads only that output sees the description.  The combined cone behaves in the same way: it removes the cross
edge of `Combined.diamond99` that the route cone keeps (`Combined.classFixed_view_dependence`), while preparation
reports the description on that edge (`Combined.desc99_reported`).  That the certified route then answers a request
which preparation blocks is a separate witness (`Cascade.Reference.BlockedRequest.answered_and_blocked`).
-/

set_option autoImplicit false

namespace Cascade.Ops.EdgeOpContract

theorem coneOp_drops_undeclared (I : Input) (name ℓ : Nat) (dm : Prep.Descent) (hI : I.nDesc ≤ 99) :
    _root_.Ops.coneOp.run I 4 1 [0] [1] [⟨2, 3, .attr 0 99 true⟩] = [] ∧
      Prep.PNeed.gateDesc name 99 ∈ Prep.Supply.problems I name (Prep.Supply.link [⟨2, 3, .attr 0 99 true⟩] ℓ dm) := by
  refine ⟨by show Reduce.cone 4 _ _ _ 1 = []; decide, ?_⟩
  exact Combined.gateDesc_problem I name _ ℓ dm (List.mem_singleton_self _) (by simp [Prep.Gate.descs]) (by omega)

end Cascade.Ops.EdgeOpContract
