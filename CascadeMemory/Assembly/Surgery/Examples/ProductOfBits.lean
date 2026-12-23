import Cascade.Assembly

/-!
# The product pre-surgery on two bits

One closed example: the cases are pairs of bits, the inside reads the first, the outside the second,
and the interface carries nothing.  It amalgamates, and neither readout is a function of the interface
value (`Cascade.Observation.FibreConstancy.amalg_without_fd` for the outside,
`Cascade.Observation.PointDetermination.Correspondences.prod_no_fdins` for the inside).
-/

namespace Cascade.Assembly.Surgery.Examples.ProductOfBits

open Cascade.Assembly

/-- The product pre-surgery on `Bool × Bool`. -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

end Cascade.Assembly.Surgery.Examples.ProductOfBits
