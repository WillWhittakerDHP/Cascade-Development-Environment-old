import CascadeMemory.Excursion.Hiding.ChangingParts
import CascadeMemory.Excursion.Hiding.CorrelatedFamilies
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Route questions under a law of configurations

For a law on the configurations of several separated parts, the image law on their port records gives the joint law
of the answers to all exact walk questions between exterior vertices, hence the probability of each question, as the
image of a family gives its possible joint answers (`CorrelatedFamilies.field_whole_eq`).  The record law keeps the
parts together; the laws of the parts one at a time are not enough.

For a part that a traversal changes, under a law of the part and its starting condition together, the image law on the
set of traversal sequences the part can perform gives the joint law of which routes exist (`map_route_eq`).  The
configuration is drawn once, before the route; chance drawn afresh at each traversal is not treated.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteLaws

open Cascade.Excursion Passage CorrelatedFamilies ChangingParts

theorem map_eq_of_support {Cfg R A : Type*} (μ : PMF Cfg) {f : Cfg → A} {r : Cfg → R} {h : R → A}
    (e : ∀ g ∈ μ.support, f g = h (r g)) : μ.map f = (μ.map r).map h := by
  classical
  rw [PMF.map_comp]
  ext A
  simp only [PMF.map_apply]
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ μ.support
  · rw [e g hg]; rfl
  · simp [(PMF.apply_eq_zero_iff μ g).2 hg]

theorem map_whole_eq {V ι Cfg : Type} {C : WRel V} {In Face : ι → V → Prop} {P : Cfg → ι → WRel V} (μ : PMF Cfg)
    (hP : ∀ g ∈ μ.support, ∀ i, PartOf (P g i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) :
    μ.map (fun g k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C (P g)) k a c) =
      (μ.map fun g i => Trav (P g i) (Face i)).map
        fun t k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C t) k a c :=
  map_eq_of_support μ fun g hg => by
    funext k a c
    exact propext (plug_family (hP g hg) hC hsep a.2 c.2)

theorem map_route_eq {V S Cfg : Type} {C : WRel V} {In Face : V → Prop} {P : Cfg → WRel (V × S)} (s : Cfg → S)
    (μ : PMF Cfg) (hP : ∀ g ∈ μ.support, PartOf (P g) (In ·.1) (Face ·.1)) (hC : CtxOf C In) :
    μ.map (fun g k (a c : {x // ¬ In x}) => ∃ t, WSteps (union (still C) (P g)) k (a.1, s g) (c.1, t)) =
      (μ.map fun g => {l | Performs (Trav (P g) (Face ·.1)) l (s g)}).map
        fun L k (a c : {x // ¬ In x}) => ∃ l ∈ L, Thread C l k a.1 c.1 :=
  map_eq_of_support μ fun g hg => by
    funext k a c
    exact propext (route_iff_performs (hP g hg) hC a.2 c.2 (s g))

end Cascade.Excursion.Hiding.RouteLaws
