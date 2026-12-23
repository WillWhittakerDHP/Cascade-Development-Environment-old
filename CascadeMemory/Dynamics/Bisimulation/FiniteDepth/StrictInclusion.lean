import CascadeMemory.Dynamics.Bisimulation.FiniteDepth.Obstruction

/-!
# Branching in the counterexample and in the complete graph

The state `s` of `Examples.Counter.CT` has infinitely many successors (`counter_infinitely_branching`).  On the complete
graph on `ℕ`, whatever the initial partition, the depth language has agreement equal to bisimilarity
(`completeGraph_every_p`).
-/

namespace Cascade.Dynamics.Bisimulation.FiniteDepth.StrictInclusion

open Bisimulation
open Cascade.Agreement
open FiniteDepth

theorem counter_infinitely_branching :
    ¬ Set.Finite {x' | Examples.Counter.CT.step () Examples.Counter.St.s x'} := by
  intro h
  have hinj : Function.Injective Examples.Counter.St.node := fun a b h => by cases h; rfl
  apply Set.infinite_range_of_injective hinj
  apply h.subset
  rintro _ ⟨n, rfl⟩
  exact Examples.Counter.Step.s_node n

theorem completeGraph_every_p (p : Setoid ℕ) :
    AgreeIsBisimilarity completeGraph p (depthLanguage completeGraph p) :=
  depth_P_of_no_pair completeGraph p fun _ _ h =>
    ⟨fun x y => p x y, ⟨fun _ _ _ _ => ⟨fun x' _ => ⟨x', trivial, p.refl' x'⟩,
      fun y' _ => ⟨y', trivial, p.refl' y'⟩⟩, fun _ _ h => h⟩,
      (omegaApprox_iff _ _ _ _).1 h 0⟩

end Cascade.Dynamics.Bisimulation.FiniteDepth.StrictInclusion
