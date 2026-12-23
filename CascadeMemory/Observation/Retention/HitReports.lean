import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.Observation.Retention.DeclaredQuestions

/-!
# Retention when the report is which tests a family meets

Families of possibilities are the states, direct image under a relation is the operation, and the report is the set of
tests in `Q` that the family meets.  Direct image is a total function on families even when the relations are not
functional, so the deterministic account applies: two families have the same future for the words over `Ω` exactly when
they meet the same of the tests pulled back along those words.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open FutureTests.Calculus Withdrawal.Ledgers.EntryLedger

theorem fut_post_iff {X O : Type} (R : O → X → X → Prop) (Q : Set (Set X)) (Ω : Set O) (D E : Set X) :
    Fut (fun D o => post R o D) (fun D => {T ∈ Q | Hit D T}) Ω D E ↔
      Same (Tests R Q {w | ∀ o ∈ w, o ∈ Ω}) D E := by
  have hr (w : List O) (D : Set X) : runOps (fun D o => post R o D) D w = FutureTests.Calculus.run R D w := by
    induction w generalizing D with
    | nil => rfl
    | cons o w ih => exact ih _
  rw [same_tests]
  simp only [Fut, hr, Same, Set.ext_iff, Set.mem_ofPred_eq, and_congr_right_iff]

end Cascade.Observation.Retention
