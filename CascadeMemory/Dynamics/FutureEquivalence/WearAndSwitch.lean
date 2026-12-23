import CascadeMemory.Dynamics.FutureEquivalence.Recurrence

/-!
# Two coordinates of one history

`Runs.wear_and_switch` in terms of future equivalence: under the law that adds to a wear and toggles a switch,
the class of the present never returns relative to the wear and returns after two steps relative to the switch.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

theorem futEq_wear_and_switch (x : ℕ × Bool) :
    (∀ i j, i < j → ¬ FutEq (Prod.map Nat.succ not) Prod.fst
        ((Prod.map Nat.succ not)^[i] x) ((Prod.map Nat.succ not)^[j] x)) ∧
      ∀ n, FutEq (Prod.map Nat.succ not) Prod.snd
        ((Prod.map Nat.succ not)^[n] x) ((Prod.map Nat.succ not)^[n + 2] x) := by
  constructor
  · intro i j hij h
    have := h 0
    simp [Nat.succ_iterate] at this
    omega
  · intro n k
    simp only [← Function.iterate_add_apply, Prod.map_iterate, Prod.map_snd, ← Nat.add_assoc,
      Function.iterate_succ_apply', Bool.not_not]

end Cascade.Dynamics.FutureEquivalence
