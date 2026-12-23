import CascadeMemory.Family.Expansion.ConsequentialRefinement

/-!
# Readings that complete `s` and say nothing alone

In both models every outcome of `o` by itself leaves every answer to `q` possible, although `(s, o)` settles
`q`.  In the first, `o` does not refine `s` either: what is finer than the present reading `s` is the pair
`(s, o)`, not the further reading `o`.

A further reading `o` earns its place beside `s` only by a pair of the family that `s` confuses for `q` and `o`
separates, and it completes `s` when it separates all of them (`Refinement.resolves_pair_iff`).  So a reading that
is a function of `s` adds nothing (`Refinement.presentation_resolves_iff`), and a confused pair outside the family
does not count: on a smaller family `s` may already settle `q` (`Differential.restriction_makes_unneeded`).  That
some feature is there to be read, such as which ends a connection has, is therefore no reason to add it.  Nor does
separating one confused pair settle `q`: it may leave every outcome with all the answers it had before
(`FourPoint.converse_fails`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Examples

open Cascade.Observation Cascade.Family Cascade.Answer

theorem XorAxis.o₁_silent :
    (∀ c, Field (restrict Set.univ fun m => o₁ m = c) q = Set.univ) ∧ ¬ Resolves Set.univ o₁ s :=
  ⟨fun c => Set.eq_univ_of_forall fun a => ⟨(xor a c, c), ⟨trivial, rfl⟩, by simp [q]⟩,
    fun h => absurd (h (false, false) trivial (true, false) trivial rfl) (by decide)⟩

theorem Differential.control_silent (c : ℤ) :
    Field (restrict Γshared fun p => o p = c) q = Set.univ :=
  Set.eq_univ_of_forall fun m => ⟨(c, c, m), ⟨rfl, rfl⟩, rfl⟩

end Cascade.Family.Expansion.Examples
