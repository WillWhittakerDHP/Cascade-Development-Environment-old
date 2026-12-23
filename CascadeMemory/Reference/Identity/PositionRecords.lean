import CascadeMemory.Reference.Identity.ProfileRival

/-!
# Records of position tell twins apart without naming them

Two bodies alike in every attribute stand in two places.  A case is a placement `s` with the body `b` asked about, and
`At` says at which place that body is.  In a given placement these records separate the bodies, and none of them says
which body it is.  Exchanging the bodies together with their places changes no such record, so with the placement open
the body stays open as well: this is the general limit, that records invariant under an exchange give both cases one
profile (`profile_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.ProfileRival

open _root_.Organization.Incidence (wholesOf)

/-- The placement `s` puts body `b` at the place `s ^^ b`.  With `b` the body found at an earlier occasion, `s` can also be
read as the tracking from that occasion to the later places. -/
def At (c : Bool × Bool) (p : Bool) : Prop := (c.1 ^^ c.2) = p

theorem position_records :
    (∀ s, Separates At {c | c.1 = s}) ∧ (∀ p b, ¬ ∀ c, At c p ↔ c.2 = b) ∧
      ∀ s b, wholesOf At (s, b) = wholesOf At (!s, !b) := by
  simp only [Separates, profile_eq_iff, At, Set.mem_ofPred_eq, Prod.forall]
  decide

end Cascade.Reference.Identity.ProfileRival
