import CascadeMemory.Excursion.Hiding.CorrelatedFamilies
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Route questions under a law of configurations

For a law on the configurations of several separated parts, the image law on their port records gives the joint law
of the answers to all exact walk questions between exterior vertices, hence the probability of each question, as the
image of a family gives its possible joint answers (`CorrelatedFamilies.field_whole_eq`).  The record law keeps the
parts together; the laws of the parts one at a time are not enough.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteLaws

open Cascade.Excursion Passage CorrelatedFamilies

theorem map_whole_eq {V ι Cfg : Type} {C : WRel V} {In Face : ι → V → Prop} {P : Cfg → ι → WRel V} (μ : PMF Cfg)
    (hP : ∀ g ∈ μ.support, ∀ i, PartOf (P g i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) :
    μ.map (fun g k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C (P g)) k a c) =
      (μ.map fun g i => Trav (P g i) (Face i)).map
        fun t k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C t) k a c := by
  classical
  rw [PMF.map_comp]
  ext A
  simp only [PMF.map_apply]
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ μ.support
  · congr 2
    funext k a c
    exact propext (plug_family (hP g hg) hC hsep a.2 c.2)
  · simp [(PMF.apply_eq_zero_iff μ g).2 hg]

end Cascade.Excursion.Hiding.RouteLaws
