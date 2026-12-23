import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Operations that cannot always be performed

An operation that may be undefined is `act : S → Op → Option S`.  If being undefined is itself reported, it is a total
operation on `Option S`, and future equivalence is agreement on which words can be performed and on the report after
each (`fut_bind_iff`); the results about total operations then supply the least self-updating record.  If only the words
that both states can perform are compared, agreement need not be transitive (`agreeWhereDefined_not_trans`), so there
need be no summary whose kernel it is.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Withdrawal.Ledgers.EntryLedger (runOps Fut)

variable {S Op O : Type}

theorem runOps_bind (act : S → Op → Option S) (w : List Op) (x : Option S) :
    runOps (fun x o => x.bind (act · o)) x w = x.bind (w.foldlM act ·) := by
  induction w generalizing x with
  | nil => cases x <;> rfl
  | cons o w ih => exact (ih _).trans (by cases x <;> rfl)

theorem fut_bind_iff {act : S → Op → Option S} {obs : S → O} {Ω : Set Op} {s s' : S} :
    Fut (fun x o => x.bind (act · o)) (Option.map obs) Ω (some s) (some s') ↔
      ∀ w : List Op, (∀ o ∈ w, o ∈ Ω) → (w.foldlM act s).map obs = (w.foldlM act s').map obs := by
  simp only [Fut, runOps_bind, Option.bind_some]

/-- Equal reports after every word from `Ω` that both states can perform. -/
def AgreeWhereDefined (act : S → Op → Option S) (obs : S → O) (Ω : Set Op) (s s' : S) : Prop :=
  ∀ w : List Op, (∀ o ∈ w, o ∈ Ω) → ∀ t ∈ w.foldlM act s, ∀ t' ∈ w.foldlM act s', obs t = obs t'

/-- The operation takes `0` to `3` and `2` to `4` and cannot be performed elsewhere; the report is true at `3` alone. -/
theorem agreeWhereDefined_not_trans :
    let R := AgreeWhereDefined (fun (s : Fin 5) (_ : Unit) => ![some 3, none, some 4, none, none] s)
      (fun s => decide (s = 3)) Set.univ
    R 0 1 ∧ R 1 2 ∧ ¬ R 0 2 := by
  refine ⟨?_, ?_, fun h => absurd (h [()] (by simp) 3 rfl 4 rfl) (by decide)⟩ <;>
  · rintro (_ | ⟨_, w⟩) - t ht t' ht'
    · cases ht; cases ht'; rfl
    · first | cases ht | cases ht'

end Cascade.Observation.Retention
