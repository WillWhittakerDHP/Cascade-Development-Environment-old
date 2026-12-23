import CascadeMemory.Organization.Lift.SameSite

/-!
# One occurrence and one portion without one fitting

Some occurrence does both and some portion receives both, and still no occurrence does both at one portion: the converse
of `Cascade.Organization.Lift.SameSite.sameFit_imp` fails.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.SameSite

theorem sameOcc_sameWit_not_sameFit :
    SameOcc (O := Bool) Eq Ne ∧ SameWit (X := Bool) Eq Ne ∧ ¬ SameFit (O := Bool) Eq Ne := by
  unfold SameOcc SameWit SameFit
  decide

end Cascade.Organization.Lift.SameSite
