import Cascade.Assembly

/-!
# The product pre-surgery on two bits

One closed example: the cases are pairs of bits, the inside reads the first, the outside the second,
and the interface carries nothing.  It amalgamates, and neither readout is a function of the interface
value.  B1-A03's lead (`Observation/FibreConstancy/Resolution.lean`, `amalg_without_fd`), RR-14's
second critic (`Assembly/FieldLocality/Dependencies.lean`, `prod_amalg_no_fd`), the Chapter 10
critic (`Assembly/FieldLocality/DiagonalEvidence.lean`) and the B1-B91 lexical probes
(`Observation/PointDetermination/Correspondences.lean`) all state results about this one value; it
is here so that none of them imports another for it.  Nothing here is adopted.
-/

namespace Cascade.Assembly.Surgery.Examples.ProductOfBits

open Cascade.Assembly

/-- The product pre-surgery on `Bool × Bool`. -/
def prodS : PreSurgery (Set.univ : Set (Bool × Bool)) Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

end Cascade.Assembly.Surgery.Examples.ProductOfBits
