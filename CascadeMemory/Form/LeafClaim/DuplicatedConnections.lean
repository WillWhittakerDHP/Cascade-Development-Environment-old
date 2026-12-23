import CascadeMemory.Form.LeafClaim.PortionFormulas

/-!
# Duplicating a portion that carries a connection

`Counterexamples.dup_invariant_routes` covers the claims with no direct-incidence atom `inFrom` (`edgeFree`),
bounded-route claims included. "Every portion of `2` receives a connection from `2`" is not of that kind, and it is
lost when the connected portion is copied without its connections (`dup_not_invariant`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.PortionFormulas.OneHolder

open _root_.Form _root_.Form.Pres

theorem dup_not_invariant (w : LVal) : OneHolder.P.Completes (dupC OneHolder.G₁ 7 8) ∧
    (QF.alls 2 (.inFrom 2)).holds OneHolder.P OneHolder.G₁ w ∧
    ¬ (QF.alls 2 (.inFrom 2)).holds OneHolder.P (dupC OneHolder.G₁ 7 8) (dupW w 7 8) := by
  refine ⟨(OneHolder.P.completesB_iff _).1 (by decide), ?_, ?_⟩ <;>
    simp only [QF.holds, LF.holds, ← denB_iff] <;> decide

end Cascade.Form.LeafClaim.PortionFormulas.OneHolder
