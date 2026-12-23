import Mathlib.Data.Set.Defs

/-!
# Coordinatewise location

Evidence `E` about a family of components is *located to* a set `K` of components when every case of
`E` breaks the requirement of some component in `K`.  `Division.LocatedTo` generalizes this to duties given as sets
of histories, and `Division.locatedTo_coord` identifies the present notion as the case of coordinatewise duties.
-/

namespace Cascade.DutyAssignment.Services.Division

variable {ι : Type} {X : ι → Type}

/-- Coordinatewise location: every case of `E` breaks the requirement `P i` of some component
`i ∈ K`.  Empty evidence is located to every `K`, the empty set included, and warrants nothing: only for nonempty `E` is
location to `K` a warranted violation of the requirements on `K`. -/
def CoordLocatedTo (E : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) : Prop :=
  ∀ v ∈ E, ∃ i ∈ K, v i ∉ P i

end Cascade.DutyAssignment.Services.Division
