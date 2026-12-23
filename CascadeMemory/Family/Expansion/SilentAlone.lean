import CascadeMemory.Family.Expansion.ConsequentialRefinement

/-!
# Readings that complete `s` and say nothing alone

In both models every outcome of `o` by itself leaves every answer to `q` possible (`XorAxis.o₁_silent`,
`Differential.control_silent`), although `(s, o)` settles `q`.  In the first, `o` does not refine `s` either: what is
finer than the reading `s` is the pair `(s, o)`, not `o`.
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
