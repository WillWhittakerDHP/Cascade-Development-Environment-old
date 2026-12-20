import Mathlib.Data.Set.Image

/-!
# The fibres of a map, as a family of sets

`fibres f` is the family `{f ⁻¹' {m}}` over every value `m` of the codomain, the empty fibres over
values not taken included (so it is not Mathlib's `Function.Fiber`, which ranges over the points of the
domain).  It is the region family whose region edges are the zoomed edges
(`Cascade.Organization.Lift.RegionRoutes.zoomRel_iff_onRegions`) and the family of interface cells added to the part-2 tests
(`Cascade.FutureTests.Calculus.P₂`).
-/

/-- The fibres of `f`, as a family of sets. -/
def Cascade.Family.Fibres.fibres {N : Type*} {M : Type*} (f : N → M) : Set (Set N) := {S | ∃ m, S = f ⁻¹' {m}}
