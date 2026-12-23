import CascadeMemory.Excursion.Hiding.PortTesting

/-!
# Testing from the accessible vertices of an assembled whole

With the surrounding organization `C₀` left in place and only the vertices of `Acc` within reach, everything
inaccessible is one hidden part whose interface is `Acc`.  A question about the configuration is settled by all
bounded route experiments made from `Acc`, with any added positive passages between accessible vertices, exactly
when it is settled by the least lengths between accessible vertices through the assembled whole.  All passages
have positive length, and passage is stateless: an experiment does not change the part.

Open: the corresponding exact record when traversal changes the configuration, so that one experiment alters what the
next can find; and when passages are open under conditions that differ from place to place or with what is passing,
and the experimenter controls only some of those conditions.

Giving or restricting access for observation is a capability of an organization that a division of the subject by
membership, roles, connection, change, laws, capacity, function and evidence can leave without a place, as it can
geometry and surroundings.  Whether a proposed division leaves one out is an open question about the division, not yet
a mathematical one: it would need the division and a rule that assigns each notion its part.  What a restriction of
access conceals is stated below.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.AccessibleEndpoints

open Cascade.Observation Passage Interfaces

theorem resolves_iff_portBound {V Cfg A : Type} {Acc : V → Prop} {C₀ : WRel V} {P : Cfg → WRel V}
    (h₀ : Pos C₀) (h : ∀ g, Pos (P g)) (Γ : Set Cfg) (q : Cfg → A) :
    Resolves Γ (Cascade.Agreement.view (outcome (In := fun x => ¬ Acc x) fun g => union C₀ (P g))) q ↔
      Resolves Γ (fun g => portBound (union C₀ (P g)) Acc) q :=
  have hd : Interfaces.Disjoint (fun x => ¬ Acc x) Acc := fun _ h => not_not.2 h
  have hP g : PartOf (union C₀ (P g)) (fun x => ¬ Acc x) Acc := fun _ x y _ =>
    ⟨(em (Acc x)).symm, (em (Acc y)).symm⟩
  have hp g := pos_union h₀ (h g)
  ⟨concealment _ hd hP hp, (port_recoverable _ hd hP hp Γ).trans⟩

end Cascade.Excursion.Hiding.AccessibleEndpoints
