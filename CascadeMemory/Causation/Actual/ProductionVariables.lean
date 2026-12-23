import CascadeMemory.Causation.Actual.BarrierPreemption
import CascadeMemory.Causation.Actual.MinimalEdits

/-!
# What the stopped-at variables add to the barrier model

The model with the variables `S0`, `S1` ("stopped at barrier 0, 1") has the stop profile of the flat accounts, and
these variables name the arresting barrier (`vals_none`).  With both barriers closed, modified and updated
Halpern–Pearl causation in the model name that barrier alone (`cause_iff_arrester`), while the minimal defeating edits
of the barriers, with the other variables recomputed, name both, and neither barrier is a modified cause at the level
of the barriers, that is, in every minimal exact certificate (`updatedCause_roots`).  So neither correspondence
survives the added variables.  What separates the updated notions is the restoring of actual values in the updated
clause (`updHPRestoring_iff`).  No intervention on the four variables separates the two orders by the stop bit;
reading a stopped-at variable does (`stopOf_eq`, `stoppedAt_differs`).

Open: which refinement of a model by process variables and their laws is warranted in general, and what kind of
evidence licenses it, be it contact, transfer or the order of a process.  To state this one must supply what counts as
evidence, which refinements are candidates, and when evidence licenses one of them.

Open as well: under which premises a response or stopping law is warranted for a particular connection of bearers.
Here the stopping law and the order are supplied, and `Assembly.Ports.AffineWriterReader.value_open_without_each` shows
a connection whose value stays open until its laws are.  To state the question one must supply what it is for a law to
apply to a bearer, and what warrants it.
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.BarrierPreemption

open Inquiry.Attribution.InterventionEquivalence MinimalEdits

/-- The production variables are read the same way in both orders, so observing them names the arrester without the
stopping law or the order. -/
theorem vals_none (o : Order) (s : Settings) :
    stopOf o (s 0) (s 1) (fun _ => none) = stops o s ∧
      ∀ k : Fin 2, get (vals o (s 0) (s 1) fun _ => none) (k + 2) = true ↔ arrester o s = some k := by
  cases o <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [stopOf, vals, stops, arrester, h0, h1, Fin.forall_fin_two, get]

theorem cause_iff_arrester (o : Order) (k : Fin 2) :
    (modHP o k = true ↔ arrester o bothClosed = some k) ∧ (updHP o k = true ↔ arrester o bothClosed = some k) := by
  revert o k
  rintro (_ | _) <;> decide +kernel

theorem updatedCause_roots (o : Order) (k : Fin 2) :
    let f : Settings → Prop := fun s => stopOf o (s 0) (s 1) (fun _ => none) = true
    UpdatedCause (α := fun _ => Bool) f bothClosed k ∧ ¬ ModifiedCause (α := fun _ => Bool) f bothClosed k := by
  simp only [(vals_none o _).1]
  refine ⟨⟨by cases o <;> rfl, fun j => decide (j = k), false, by simp [bothClosed], ?_, fun S hS => ?_⟩, ?_⟩
  · cases o <;> fin_cases k <;> decide
  · have hk : k ∉ S := fun h => by simpa [bothClosed] using hS h
    cases o <;> fin_cases k <;> simp_all [stops, bothClosed]
  · rintro ⟨-, x, hx⟩
    cases o <;> fin_cases k <;> simp [stops, bothClosed] at hx

/-- Updated Halpern–Pearl causation as in `updHP`, with the sets `Z'` restored to actual values taken from `zs` only. -/
def updHPRestoring (zs : List V4) (o : Order) (k : Nat) : Bool :=
  stopOf o true true (fun _ => none) &&
  all4.any fun m => !(get m k) && all4.any fun w => bools.any fun x =>
    !(stopOf o true true (iv o k x m w none4)) &&
    all4.all fun m' => zs.all fun z =>
      if idx.all (fun j => (!(get m' j) || get m j) && (!(get z j) || (!(get m j) && j != k)))
      then stopOf o true true (iv o k (get (actual o) k) m' w z)
      else true

/-- Restoring nothing, both barriers pass; restoring only the candidate's own stopped-at variable already leaves the
arrester alone. -/
theorem updHPRestoring_iff (o : Order) (k : Fin 2) :
    updHPRestoring all4 o k = updHP o k ∧ updHPRestoring [none4] o k = true ∧
      (updHPRestoring [none4, (false, false, k == 0, k == 1)] o k = true ↔ arrester o bothClosed = some k) := by
  refine ⟨rfl, ?_⟩
  revert o k
  rintro (_ | _) <;> decide +kernel

theorem stopOf_eq (s0 s1 : Bool) (I : Nat → Option Bool) :
    stopOf .firstThenSecond s0 s1 I = stopOf .secondThenFirst s0 s1 I := by
  simp only [stopOf, vals]
  cases I 2 <;> cases I 3 <;> cases (I 0).getD s0 <;> cases (I 1).getD s1 <;> simp

/-- With both barriers closed, set `S0` to `x` and read `S1`. -/
theorem stoppedAt_differs (x : Bool) :
    let I : Nat → Option Bool := fun j => if j = 2 then some x else none
    get (vals .firstThenSecond true true I) 3 = !x ∧ get (vals .secondThenFirst true true I) 3 = true := by
  cases x <;> decide

end Cascade.Causation.Actual.BarrierPreemption
