import CascadeMemory.Form.Splits.Hull.Boxes
import CascadeMemory.Organization.Views.BooleanReadings

/-!
# One mode suffices iff the criterion is its own hull over single parts

The hull over single parts is the least box containing the criterion, and equals the canonical
candidate that `BooleanReadings` builds from the separate parts.
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.BooleanReadings

open Form.Splits.LocalHull Form.Glue.Attachment

variable {P : Type} {V : P → Type} (Cr : Set (∀ p, V p))

theorem canon_singles : canon (singles P) (familyOf Cr) = H (fun p => {p}) Cr := by
  ext g
  simp only [canon, singles, familyOf, Set.mem_setOf_eq, Set.forall_mem_range, H]
  exact forall_congr' fun p => exists_congr fun d => and_congr_right fun _ =>
    eq_comm.trans (proj_eq_iff {p} g d)

theorem represents_unit_iff_hull :
    (∃ R : Reading Unit V, Represents R Cr) ↔ H (fun p => {p}) Cr = Cr :=
  (represents_unit_iff Cr).trans (hull_singletons_eq_iff Cr).symm

end Cascade.Organization.Views.BooleanReadings
