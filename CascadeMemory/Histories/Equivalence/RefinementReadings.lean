import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Key simulation and failures as refinement notions

A key is a simulation exactly when its classes form a stable partition (`keySim_iff_isBisim`).  So the coarsest such key
that settles a given report is the coarsest stable refinement of the report (`csr_isBisim`, `le_csr`), and joining the
partitions of such keys gives such a key (`isBisim_sSup`).  Keeping two of them together need not
(`keySim_pair_fails`).

Equality of failures is future equivalence on the sets of possible presents, for the report that says which sets of
labels some possible present refuses (`failEq_iff_fut`).  So what holds of future equivalence for total deterministic
operations, such as the least record (`Observation.Retention.relational_record`) and the criterion for mixed repertoires
(`Observation.Retention.fut_union_iff`), holds of failures.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Runs (LTS Run)
open Withdrawal.Ledgers.EntryLedger (Fut runOps)
open FutureTests.Calculus (post)

variable {X L K : Type}

theorem keySim_iff_isBisim (S : LTS X L) (κ : X → K) :
    KeySim S κ ↔ Dynamics.Bisimulation.IsBisim ⟨fun a x y => S.step x a y⟩ (Setoid.ker κ) :=
  ⟨fun h x y e a => ⟨fun x' => h x y a x' e,
      fun y' hy => (h y x a y' e.symm hy).imp fun _ => .imp_right Eq.symm⟩,
    fun h x x' a y e => (h x x' e a).1 y⟩

/-- `0` steps to `2` and `3`, and `1` to `4` and `5`.  The keys match these successors in the two possible ways. -/
theorem keySim_pair_fails :
    let S : LTS (Fin 6) Unit := ⟨fun x _ y => x = 0 ∧ (y = 2 ∨ y = 3) ∨ x = 1 ∧ (y = 4 ∨ y = 5)⟩
    let κ : Fin 6 → Fin 3 := ![0, 0, 1, 2, 1, 2]
    let κ' : Fin 6 → Fin 3 := ![0, 0, 1, 2, 2, 1]
    KeySim S κ ∧ KeySim S κ' ∧ ¬ KeySim S fun x => (κ x, κ' x) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold KeySim; decide
  · unfold KeySim; decide
  · obtain ⟨y, hy, e⟩ := h 0 1 () 2 rfl (by decide)
    revert y; decide

theorem failEq_iff_fut (S : LTS X L) (x x' : X) :
    FailEq S x x' ↔ Fut (fun D a => post (fun a y z => S.step y a z) a D)
      (fun D => {R | ∃ z ∈ D, Refuses S z R}) Set.univ {x} {x'} := by
  have run (w : List L) (D : Set X) (z : X) :
      z ∈ runOps (fun D a => post (fun a y z => S.step y a z) a D) D w ↔ ∃ y ∈ D, Run S y w z := by
    induction w generalizing D with
    | nil => simp [runOps, Run.nil_iff]
    | cons a w ih =>
      refine (ih _).trans ?_
      simp only [post, Set.mem_ofPred_eq, Run.cons_iff]
      grind
  simp only [FailEq, Failures, Fut, Set.ext_iff, Prod.forall, Set.mem_ofPred_eq, run, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_univ, implies_true, forall_const]

end Cascade.Histories.Equivalence
