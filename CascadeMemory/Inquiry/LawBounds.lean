import Cascade.Reference.Consequences
import Inquiry.Which

/-!
# One bound on the laws a formula calls, under two names
-/

set_option autoImplicit false

namespace Cascade.Inquiry

theorem lawsBelow_eq_callsBelow : _root_.Inquiry.lawsBelow = Reference.callsBelow := by
  funext n φ
  induction φ <;> simp_all [_root_.Inquiry.lawsBelow, Reference.callsBelow]

end Cascade.Inquiry
