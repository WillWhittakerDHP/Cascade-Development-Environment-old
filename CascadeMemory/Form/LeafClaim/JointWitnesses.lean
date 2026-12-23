import CascadeMemory.Inquiry.Wanted
import Form.LeafClaimJoint
import Mathlib.Computability.Partrec

/-!
# A procedure for joint leaf questions

The question form and its verdict over the joint family are defined, and no procedure decides the verdict beyond
the questions that embed a joint question (`Form.LeafClaim.JLeafClaim.jointAsk_eq_jp`). Constraints and reports
can remove the least and the greatest completion from the joint family, so the method used over a presentation does not
carry over. A computable bound on the leaves a possible answer needs would leave a finite search.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim

open _root_.Form _root_.Form.Joint _root_.Form.LeafClaim _root_.Form.LeafClaim.JLeafClaim

/-- **Bounded witnesses for joint leaf questions**, for the bodies the presentation-level procedure answers: positive
existential, or one universal quantifier over a positive existential matrix, each with its standard presupposition.
Other bodies and other presuppositions are not covered.

Expected route, not carried out. For every answer except yes to a universal body, restrict the completion to the leaves
that witness presence, the known connections, the closed route atoms that hold, and the answer. For yes to a universal
body, merge the leaves that have the same owner and the same distances, up to the largest bound read, from and to the
ends of each closed route atom (a distance to an end counted over walks of at least one connection). The closed route
atoms keep their values and the positive matrix is preserved. -/
def joint_witness_bounded : Wanted :=
  ⟨∃ b : ℕ → ℕ, Computable b ∧ ∀ (J : JInput) (φ : PF JF), J.wf = true →
    (φ.PosEx ∨ ∃ i x ψ, φ = .all i x ψ ∧ ψ.PosEx) → ∀ a, JPPossible J (PQ.std φ) a →
      ∃ s, J.JAdm s ∧ jpAns J s (PQ.std φ) = a ∧ s.G.leaves.length ≤ b (sizeOf J + sizeOf φ)⟩

end Cascade.Form.LeafClaim
