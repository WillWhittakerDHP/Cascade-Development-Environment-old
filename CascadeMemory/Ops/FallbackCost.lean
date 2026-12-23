import CascadeMemory.Inquiry.Wanted
import Combined.Public

/-!
# The cost of the general route after a class refusal

An admitted request outside the class of the direct route is left to `Combined.Public.generalT`, which no allowance
bounds.  `superpolynomialFallback` asks for requests there on which the counted search of that route exceeds every
polynomial.  The count is of the search alone: the general route also grounds the formula and chooses a variable order,
and neither has a work model, so nothing bounds the whole call.
-/

set_option autoImplicit false

namespace Cascade.Ops.FallbackCost

open Prep Combined.Public
open _root_.Ops hiding Costed

/-- The size of an input and a request of the link shape: formulas, candidate lists, the tables of the organization,
gates and the bound on the link in unary.  The magnitude of identifiers is not counted. -/
def requestSize (I : Input) (sh : Shape) : ℕ :=
  I.size + I.policy.length + (tabC I.org).work + sh.φ.size + (sh.edges.map fun e => e.gate.toFml.size + 1).sum + sh.ℓ

/-- For every `k` some admitted request of the supported shape, in the class for no array of heights, costs the
unbudgeted search of the general route more than `requestSize ^ k + k` operations.

The class is `ClassT` and not a refusal by `Combined.Public.publicT`, which past a certain size refuses by its
certificate before it tests the class.  `n` descriptions with the same `n` candidates and pairwise not coreferent
should serve: before the last of them is processed, every order has kept all the others, with their `n !` joint values.
-/
def superpolynomialFallback : Cascade.Wanted := ⟨
  ∀ k : ℕ, ∃ (S : Catalogue) (I : Input) (r : Request) (sh : Shape), shapeOf S r = some sh ∧
    (admT I sh (tabC I.org).val).val = none ∧ (¬ ∃ h, ClassT S I r sh h) ∧
    requestSize I sh ^ k + k < (Reference.runPolar I (elabQ S I r) none).2.ops⟩

end Cascade.Ops.FallbackCost
