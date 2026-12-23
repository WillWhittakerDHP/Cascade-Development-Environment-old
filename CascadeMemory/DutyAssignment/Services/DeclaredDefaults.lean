import Cascade.Observation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# A declaration, the value in use, the physical value and an indication

A declaration may be absent, and then a default is in use.  The declaration resolves the value in use exactly when the
cases of the family without a declaration share one default (`resolves_inUse_iff`).  When all four of the default, the
declaration, the physical value and the indication are free, the declaration does not resolve the value in use, and
neither the physical value nor the indication is resolved by all the other readings together (`readings_separate`):
cases that differ only in the physical value, or only in the observation channel, tell the failures apart.  So neither
the value in use nor the indication, alone, resolves the physical value.  The default is an added coordinate: for a view
and a question that do not read it, `Resolves` is by its definition the same condition on the cases with the default
left out.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.DeclaredDefaults

open Cascade.Observation (Resolves)

theorem resolves_inUse_iff {M X : Type} {Γ : Set M} (declared : M → Option X) (default : M → X) :
    Resolves Γ declared (fun m => (declared m).getD (default m)) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, declared m = none → declared m' = none → default m = default m' := by
  constructor
  · intro h m hm m' hm' e e'
    simpa [e, e'] using h m hm m' hm' (e.trans e'.symm)
  · intro h m hm m' hm' e
    cases e' : declared m' with
    | none => simpa [e, e'] using h m hm m' hm' (e.trans e') e'
    | some x => simp [e, e']

/-- A situation is a declaration, a default, a physical value and an indication. -/
theorem readings_separate :
    let inUse : Option Bool × Bool × Bool × Bool → Bool := fun m => m.1.getD m.2.1
    ¬ Resolves Set.univ Prod.fst inUse ∧
      ¬ Resolves Set.univ (fun m => (m.1, inUse m, m.2.2.2)) (fun m => m.2.2.1) ∧
      ¬ Resolves Set.univ (fun m => (m.1, inUse m, m.2.2.1)) (fun m => m.2.2.2) := by
  simp only [Resolves, Set.mem_univ, true_imp_iff]
  decide

end Cascade.DutyAssignment.Services.DeclaredDefaults
