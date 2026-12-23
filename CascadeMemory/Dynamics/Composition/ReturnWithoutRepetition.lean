import CascadeMemory.Dynamics.Courses.Excursions
import CascadeMemory.Histories.JointReturns.SharedOccurrences

/-!
# A joint return need not make the joint course repeat

One autonomous deterministic system repeats its course after a return (`Runs.periodic_of_return`).  An infinite
joint course of two deterministic components need not, because the schedule chooses which of them moves next;
nor need one with a single deterministic component, even when the same shared label occurs at every step.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Composition

open Runs Courses Histories.JointReturns

theorem free_schedule_return_without_repetition :
    ∃ (S T : LTS Bool Bool) (l : ℕ → Bool) (z : ℕ → Bool × Bool), Deterministic S ∧ Deterministic T ∧
      (∀ n, (sync S T (· = false) (· = true)).step (z n) (l n) (z (n + 1))) ∧
      Returns z 0 2 ∧ z 1 ≠ z 3 := by
  let l : ℕ → Bool := fun n => decide (2 ≤ n)
  let z : ℕ → Bool × Bool :=
    Nat.rec (false, false) fun n p => if l n then (p.1, !p.2) else (!p.1, p.2)
  have h : ∀ x (_ : Bool) y y', y = (!x) → y' = (!x) → y = y' := fun _ _ _ _ h h' => h.trans h'.symm
  refine ⟨⟨fun x _ y => y = !x⟩, ⟨fun x _ y => y = !x⟩, l, z, h, h, fun n => ?_, ⟨by decide, rfl⟩, by decide⟩
  have hz : z (n + 1) = if l n then ((z n).1, !(z n).2) else (!(z n).1, (z n).2) := rfl
  cases hl : l n <;> simp [sync, hz, hl]

theorem one_deterministic_return_without_repetition :
    ∃ (S : LTS Bool Unit) (T : LTS Unit Unit) (z : ℕ → Bool × Unit), Deterministic T ∧
      (∀ n, (sync S T (fun _ => True) fun _ => True).step (z n) () (z (n + 1))) ∧
      Returns z 0 2 ∧ z 1 ≠ z 3 :=
  ⟨⟨fun _ _ _ => True⟩, ⟨fun _ _ _ => True⟩, fun n => (decide (n = 1), ()), fun _ _ _ _ _ _ => rfl,
    fun _ => by simp [sync], ⟨by decide, rfl⟩, by decide⟩

end Cascade.Dynamics.Composition
