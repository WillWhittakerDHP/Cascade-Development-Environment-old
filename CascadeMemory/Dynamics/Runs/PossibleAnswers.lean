import CascadeMemory.Dynamics.Runs.Returns

/-!
# Possible answers about the present under a deterministic law

A total deterministic law on a finite set of beginnings never increases the number of possible presents
(`post_ncard_le`).  The answers to one question about the present can increase all the same, so the later
presents need not lie among the earlier ones.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Runs

open Cascade.Answer (Field)

theorem settled_answer_reopens :
    ∃ (f : Fin 3 → Fin 3) (A : Set (Fin 3)) (q : Fin 3 → Bool),
      Field A q = {false} ∧ Field (post ⟨fun x (_ : Unit) y => y = f x⟩ A [()]) q = {false, true} := by
  refine ⟨![0, 2, 2], {0, 1}, fun x => decide (x = 2), ?_, ?_⟩ <;> ext b <;> cases b <;>
    simp [Field, post, Run.cons_iff, Run.nil_iff]

end Cascade.Dynamics.Runs
