import Cascade.Observation
import Mathlib

/-!
# Recovering a selected past question from an endpoint

A selected past question `g` is recoverable from the endpoint `f^[k] x` iff it is constant on the endpoint map's
fibres within the compatible initial family `P`, `Resolves P (f^[k]) g`.  That is
`Cascade.Observation.resolves_iff_factor` at `obs = f^[k]`, for a nonempty answer type.

`Examples.ErasingMap`: `f (b, c) = (b, false)` loses `c` but preserves the past `b`, at every horizon `k ≥ 1`,
on the whole family.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Observation.Recovery.PastRecovery

open Cascade.Observation

namespace Examples.ErasingMap

/-- Dynamics that erase the second coordinate. -/
def f : Bool × Bool → Bool × Bool := fun p => (p.1, false)

theorem iterate_f (k : ℕ) (p : Bool × Bool) : f^[k + 1] p = (p.1, false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem first_recoverable (k : ℕ) : Resolves Set.univ (f^[k + 1]) Prod.fst := by
  intro p _ p' _ h
  rw [iterate_f, iterate_f] at h
  have h1 := congrArg Prod.fst h
  exact h1

theorem second_lost (k : ℕ) : ¬ Resolves Set.univ (f^[k + 1]) Prod.snd := by
  intro h
  have := h (false, false) trivial (false, true) trivial (by rw [iterate_f, iterate_f])
  exact Bool.noConfusion this

theorem f_not_injective : ¬ Function.Injective f := by
  intro h
  have := h (show f (false, false) = f (false, true) from rfl)
  simp at this

end Examples.ErasingMap

end Cascade.Observation.Recovery.PastRecovery
