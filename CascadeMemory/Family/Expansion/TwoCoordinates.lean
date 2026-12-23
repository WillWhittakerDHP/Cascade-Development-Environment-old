import Cascade.Observation
import Mathlib.Data.Fintype.Pi

/-!
# One view, two questions, and a distinction no single coordinate makes

On three bits viewed through the first, the first bit is resolved and the second is not until it is added.
The exclusive or of the other two is not resolved by the view with any one coordinate added, only with both.
This is relative to the presentation: a recoding can make the exclusive or a coordinate, as
`Cascade.Form.Splits.Recoding.XorRecoding.φ` does for two bits.
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Examples.TwoCoordinates
open Cascade.Observation

theorem shared_view :
    Resolves Set.univ (fun m : Fin 3 → Bool => m 0) (fun m => m 0) ∧
      ¬ Resolves Set.univ (fun m : Fin 3 → Bool => m 0) (fun m => m 1) ∧
      Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m 1)) (fun m => m 0) ∧
      Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m 1)) (fun m => m 1) := by
  simp only [Resolves, Set.mem_univ, true_imp_iff]; decide

theorem no_single_coordinate :
    (∀ i, ¬ Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m i)) (fun m => xor (m 1) (m 2))) ∧
      Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m 1, m 2)) (fun m => xor (m 1) (m 2)) := by
  simp only [Resolves, Set.mem_univ, true_imp_iff]; decide

end Cascade.Family.Expansion.Examples.TwoCoordinates
