import CascadeMemory.Inquiry.Schema.Residual
import Mathlib.Data.Fintype.Prod

/-!
# Progress is relative to a stated objective

Whether an observation makes progress depends on the question it is measured against.  Here a situation is a verdict
and the component that needs inspection.  Two observations leave the verdict equally open, and only one of them narrows the
components; a third narrows the verdict and not the components (`progress_depends_on_objective`).  So the effect on the
verdict does not give the effect on the "which component?" question, and neither objective orders the observations as the
other does.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Bridge.Examples

open Residual (graph)

theorem progress_depends_on_objective :
    let Splits (o q : Bool × Bool → Bool) : Prop := Rel.SomeSplit (fun _ => True) (graph o) q
    let verdict := Prod.fst
    let component := Prod.snd
    (¬ Splits (fun _ => true) verdict ∧ ¬ Splits (fun _ => true) component) ∧
      (¬ Splits Prod.snd verdict ∧ Splits Prod.snd component) ∧
        (Splits Prod.fst verdict ∧ ¬ Splits Prod.fst component) := by
  simp only [Rel.SomeSplit, Rel.Feasible, Rel.PossibleAns, Rel.Fld, graph]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

end Cascade.Inquiry.Schema.Bridge.Examples
