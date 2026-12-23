import Cascade.Observation
import Mathlib.Data.Fintype.Prod

/-!
# Keys kept at a cut, by consumer

Cut the runs of a labelled system after a step and keep a key.  The coarsest key sufficient for a question is, up to
renaming, the answer to it (`Observation.restates_iff_coarsest`), so what must be kept depends on the consumer.  On one
system the display, the display with the available continuations, these with the origin, and the whole run are strictly
ordered, and among the runs with one endpoint the endpoint, the origin and the whole run already differ
(`consumers_separate`).  Of the origin, one bit answers one reading, while a key that serves every numerical weight of the
origins, as a question of conservation does, determines the origin (`resolves_weights_iff`, `bit_not_weights`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent.KeysAtACut
open Cascade.Observation

/-- Steps `(source, label, target)`. -/
def steps : Finset (Fin 5 × Fin 4 × Fin 5) := {(0, 0, 2), (0, 1, 2), (1, 0, 2), (0, 2, 3), (2, 3, 4)}

/-- The runs of one step from the states `0` and `1`. -/
def runs : Finset (Fin 5 × Fin 4 × Fin 5) := steps.filter (·.1 < 2)

/-- The states `2` and `3` look alike. -/
def display (r : Fin 5 × Fin 4 × Fin 5) : Bool := r.2.2 = 4

/-- The labels of the steps that can follow a run. -/
def next (r : Fin 5 × Fin 4 × Fin 5) : Finset (Fin 4) := (steps.filter (·.1 = r.2.2)).image (·.2.1)

/-- Each key is a component of the one after it, so only the converses are stated.  Runs with one endpoint can stand for
each other in everything later. -/
theorem consumers_separate :
    ¬ Resolves {r | r ∈ runs} display (fun r => (display r, next r)) ∧
      ¬ Resolves {r | r ∈ runs} (fun r => (display r, next r)) (fun r => (display r, next r, r.1)) ∧
      ¬ Resolves {r | r ∈ runs} (fun r => (display r, next r, r.1)) id ∧
      ¬ Resolves {r | r ∈ runs ∧ r.2.2 = 2} (·.2.2) (·.1) ∧ ¬ Resolves {r | r ∈ runs ∧ r.2.2 = 2} (·.1) id := by
  simp only [Resolves, Set.mem_setOf_eq, id]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

variable {M K L : Type} {Γ : Set M} {o : M → L}

theorem resolves_weights_iff {k : M → K} : (∀ w : L → ℕ, Resolves Γ k (w ∘ o)) ↔ Resolves Γ k o := by
  classical
  refine ⟨fun h m hm m' hm' e => ?_, fun h w m hm m' hm' e => congrArg w (h m hm m' hm' e)⟩
  simpa using (h (fun l => if l = o m' then 1 else 0) m hm m' hm' e)

theorem bit_not_weights {l : L} {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ) (h : o m ≠ l) (h' : o m' ≠ l)
    (hne : o m ≠ o m') : ¬ ∀ w : L → ℕ, Resolves Γ (fun m => o m = l) (w ∘ o) := fun hw =>
  hne (resolves_weights_iff.1 hw m hm m' hm' (by simp [h, h']))

end Cascade.Sufficiency.Descent.KeysAtACut
