import CascadeMemory.Excursion.Hiding.Passage
import CascadeMemory.Observation.Retention.DeclaredQuestions
import CascadeMemory.Excursion.Hiding.PortTesting
import CascadeMemory.ChoiceSystem.Viability.FormationComparison
import CascadeMemory.Form.Graph.RouteIsolation
import CascadeMemory.Observation.Retention.ConsumerRelativeState
import CascadeMemory.Excursion.Hiding.Counterexamples

/-!
# B3-A11 · Integrated entry point

Imports every B3-A11 synthesis module together with the returned A08 and A10 modules they use, in one
environment over locked N-r2, and the independent critic's module, which imports the synthesis
modules and refines them.  Successful elaboration shows that the module identities, namespaces and
dependencies fit: A10's `Inquiry.Revision` and `Histories.Equivalence`, A08's
`ChoiceSystem.Viability.FormedPresents`, N-r2's `Excursion`, `Observation`, `Answer.Field` and
`Supply`, and the six synthesis modules coexist without duplicated declarations.

`synthesis_junction` states, in one theorem, the central junction the commission asked for: exterior
traversal, hidden conditions and the composed state of a whole.  Each conjunct is proved by a different
module, and the conjunction is only meaningful because they share one vocabulary.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.Junction

open Cascade.Answer Cascade.Observation

/-- **The junction, in one statement.**
1. The drain's whole condition is derived from its organization
   (`Form.Graph.RouteIsolation.isolates_iff`).
2. Isolation leaves the hidden trap open, a stuck valve settles it (`Form.Graph.RouteIsolation`).
3. A correlated family settles isolation while its marginals do not (`Form.Graph.RouteIsolation`).
4. Exterior bounded experiments retain exactly the least-weight port record of a hidden part, and the
   trap's present exterior record is insufficient for its future under evaporation
   (`Interfaces.Examples.EvaporatingTrap`, through A10's `Fut`).
5. Separate sufficiency for two operation classes is not joint sufficiency
   (`Retention.Examples.MixedOperationClasses`).
6. A08's and A10's formation differ exactly by the admitted-successor premise
   (`ChoiceSystem.Viability.FormedPresents.Comparison`). -/
theorem synthesis_junction :
    (∀ c, Form.Graph.RouteIsolation.Isolates c ↔
      (Form.Graph.RouteIsolation.wet c = true ∨ Form.Graph.RouteIsolation.closes c = true) ∧ Form.Graph.RouteIsolation.seated c = true ∧ Form.Graph.RouteIsolation.outdoor c = true) ∧
    Field {c | Form.Graph.RouteIsolation.Isolates c} Form.Graph.RouteIsolation.wet = {true, false} ∧
    Field.Determined {c | Form.Graph.RouteIsolation.Isolates c ∧ Form.Graph.RouteIsolation.closes c = false} Form.Graph.RouteIsolation.wet true ∧
    (Field Form.Graph.RouteIsolation.Correlated (fun c => decide (Form.Graph.RouteIsolation.Isolates c)) = {true} ∧
      Field Form.Graph.RouteIsolation.Marginals (fun c => decide (Form.Graph.RouteIsolation.Isolates c)) = {true, false}) ∧
    (Interfaces.portBound (Interfaces.Examples.EvaporatingTrap.part 1) Interfaces.Examples.EvaporatingTrap.Face =
        Interfaces.portBound (Interfaces.Examples.EvaporatingTrap.part 2) Interfaces.Examples.EvaporatingTrap.Face ∧
      Cascade.Agreement.view (Interfaces.outcome (In := Interfaces.Examples.EvaporatingTrap.In) Interfaces.Examples.EvaporatingTrap.part) 1 =
        Cascade.Agreement.view (Interfaces.outcome (In := Interfaces.Examples.EvaporatingTrap.In) Interfaces.Examples.EvaporatingTrap.part) 2 ∧
      ¬ Withdrawal.Ledgers.EntryLedger.Fut Interfaces.Examples.EvaporatingTrap.evaporate Interfaces.Examples.EvaporatingTrap.passes Set.univ 1 2) ∧
    (Withdrawal.Ledgers.EntryLedger.Fut Retention.Examples.MixedOperationClasses.act Retention.Examples.MixedOperationClasses.obs {true} 0 1 ∧
      Withdrawal.Ledgers.EntryLedger.Fut Retention.Examples.MixedOperationClasses.act Retention.Examples.MixedOperationClasses.obs {false} 0 1 ∧
      ¬ Withdrawal.Ledgers.EntryLedger.Fut Retention.Examples.MixedOperationClasses.act Retention.Examples.MixedOperationClasses.obs ({true} ∪ {false}) 0 1) ∧
    (false ∉ ChoiceSystem.Viability.FormedPresents.formedTo ChoiceSystem.Viability.FormedPresents.Comparison.Examples.AdmittedSuccessor.T' ChoiceSystem.Viability.FormedPresents.Comparison.Examples.AdmittedSuccessor.T'.adm () ∧
      false ∈ ChoiceSystem.Viability.FormedPresents.formedTo ChoiceSystem.Viability.FormedPresents.Comparison.Examples.AdmittedSuccessor.T' Set.univ ()) :=
  ⟨Form.Graph.RouteIsolation.isolates_iff, Form.Graph.RouteIsolation.isolation_leaves_trap_open, Form.Graph.RouteIsolation.stuck_valve_settles_trap,
    Form.Graph.RouteIsolation.correlated_vs_marginals, Interfaces.Examples.EvaporatingTrap.same_exterior_now_different_future,
    Retention.Examples.MixedOperationClasses.separate_not_joint, ChoiceSystem.Viability.FormedPresents.Comparison.Examples.AdmittedSuccessor.a08_ne_a10⟩

/-- **What the criticism changed, in one statement** (the critic's theorems, in the integrated build).
1. For a fixed surrounding organization, the bench-test quotient over-retains: a bypass conceals
   whether the part passes at all (`Counterexamples.Bypass.bypass_conceals_passage`).
2. With only accessible endpoints, the drain conceals the trap's condition behind a closing valve
   (`Counterexamples.Drain.drain_accessible_conceals_trap`).
3. The derived drain criterion coincides with the criterion on a hand-written list of three routes
   (`Counterexamples.Drain.isolates_iff_cutset`).
4. Concealment is single-time: waiting recovers the trap depth
   (`Counterexamples.TrapTime.trap_fut_iff`).
5. "I choose, nature responds" is strictly inside viability and incomparable with invariance
   (`ChoiceSystem.Viability.Counterexamples.QuantifierSquare.quantifier_square`). -/
theorem criticism_junction :
    ((∀ C : Interfaces.Context Interfaces.Examples.BenchTest.In, Counterexamples.Extends Interfaces.Examples.BenchTest.short C →
        ∀ S T : Fin 4 → Prop, (∀ a, S a → ¬ Interfaces.Examples.BenchTest.In a) →
        (∀ c, T c → ¬ Interfaces.Examples.BenchTest.In c) → ∀ ℓ,
          Cascade.Excursion.RouteW (Passage.union C.rel Interfaces.Examples.BenchTest.long) S T ℓ ↔
            Cascade.Excursion.RouteW (Passage.union C.rel Interfaces.none) S T ℓ) ∧
      ¬ Interfaces.BoolEq (Passage.Trav Interfaces.Examples.BenchTest.long Interfaces.Examples.BenchTest.Face)
          (Passage.Trav (Interfaces.none : Passage.WRel (Fin 4)) Interfaces.Examples.BenchTest.Face)) ∧
    ((∀ a b : Fin 8, Counterexamples.Drain.Acc b → ∀ k,
        Cascade.Excursion.Steps (Form.Graph.RouteIsolation.E Counterexamples.Drain.dry) k a b ↔
          Cascade.Excursion.Steps (Form.Graph.RouteIsolation.E Counterexamples.Drain.wetC) k a b) ∧
      ¬ Interfaces.BoolEq (Passage.Trav (Form.Graph.RouteIsolation.trap Counterexamples.Drain.dry) Form.Graph.RouteIsolation.trapFace)
          (Passage.Trav (Form.Graph.RouteIsolation.trap Counterexamples.Drain.wetC) Form.Graph.RouteIsolation.trapFace)) ∧
    (∀ c, Form.Graph.RouteIsolation.Isolates c ↔ Counterexamples.Drain.cutIsolates c = true) ∧
    (∀ d d', Withdrawal.Ledgers.EntryLedger.Fut Interfaces.Examples.EvaporatingTrap.evaporate Interfaces.Examples.EvaporatingTrap.passes Set.univ d d'
      ↔ d = d') ∧
    ((true ∈ ChoiceSystem.Predecessor.V (ChoiceSystem.Viability.FormedPresents.viabChoice ChoiceSystem.Viability.Counterexamples.QuantifierSquare.U) ∧
        true ∈ ChoiceSystem.Viability.FormedPresents.Inv ChoiceSystem.Viability.Counterexamples.QuantifierSquare.U ∧
        true ∉ ChoiceSystem.Predecessor.V (ChoiceSystem.Viability.rviabChoice ChoiceSystem.Viability.Counterexamples.QuantifierSquare.U)) ∧
      (true ∈ ChoiceSystem.Predecessor.V (ChoiceSystem.Viability.rviabChoice ChoiceSystem.Viability.FormedPresents.Examples.AdmittedConditions.T₂) ∧
        true ∉ ChoiceSystem.Viability.FormedPresents.Inv ChoiceSystem.Viability.FormedPresents.Examples.AdmittedConditions.T₂)) :=
  ⟨Counterexamples.Bypass.bypass_conceals_passage, Counterexamples.Drain.drain_accessible_conceals_trap,
    Counterexamples.Drain.isolates_iff_cutset, Counterexamples.TrapTime.trap_fut_iff, ChoiceSystem.Viability.Counterexamples.QuantifierSquare.quantifier_square⟩

end Cascade.Excursion.Hiding.Junction
