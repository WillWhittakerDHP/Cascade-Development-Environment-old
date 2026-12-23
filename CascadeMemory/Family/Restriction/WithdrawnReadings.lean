import Cascade.Family

/-!
# Withdrawing a reading and allowing for a change

A record says that something read `x` then, and the state is supposed to persist until now.  Withdrawing the
reading, and keeping it but dropping the persistence because the state may have changed, are different acts: they
leave the same possible states now, but the first leaves every state possible then and the second only `x`.
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

/-- A situation is a pair (state then, state now). -/
theorem withdrawal_or_change {S : Type} (x : S) :
    let reading : S × S → Prop := fun p => p.1 = x
    let persists : S × S → Prop := fun p => p.2 = p.1
    Field (restrict (restrict Set.univ reading) persists) Prod.snd = {x} ∧
      Field (restrict Set.univ persists) Prod.snd = Field (restrict Set.univ reading) Prod.snd ∧
      Field (restrict Set.univ persists) Prod.fst = Set.univ ∧
      Field (restrict Set.univ reading) Prod.fst = {x} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> simp [Field, restrict, eq_comm]
  exact fun _ => ⟨x⟩

end Cascade.Family.Restriction
