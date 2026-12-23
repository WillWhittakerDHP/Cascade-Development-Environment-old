import Cascade.Approximation

/-!
# The listed evaluator reports more than the verdict class
-/
namespace Cascade.Approximation.Bounds.ListedEvaluator

open Cascade.Approximation Cascade.Answer

/-- Every intermediate family is underdetermined, yet `evalBounds` returns two different answer lists: whether the third
answer is possible is unsettled. -/
theorem class_fixed_field_open :
    evalBounds ([0, 1] : List (Fin 3)) [0, 1, 2] id = .between [0, 1] [0, 1, 2] ∧
      ∀ G, Bounds (setOf ([0, 1] : List (Fin 3))) G (setOf [0, 1, 2]) →
        Field.Underdetermined G id := by
  constructor
  · rfl
  · intro G hG
    exact underdetermined_of_inner hG
      ⟨0, by change (0 : Fin 3) ∈ [0, 1]; decide, 1, by change (1 : Fin 3) ∈ [0, 1]; decide, by decide⟩

end Cascade.Approximation.Bounds.ListedEvaluator
