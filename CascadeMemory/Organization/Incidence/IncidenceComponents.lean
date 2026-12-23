import CascadeMemory.Organization.Incidence.TwoSortedRoutes
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Organization.Language.Incidence

/-!
# The components of an incidence, read from wholes or from participants

Join each participant to its wholes.  Two wholes lie in one component exactly when they are equal or a chain of
overlaps connects them, and two participants exactly when they are equal or a chain of co-memberships does.  The
components containing an edge are those of the inhabited wholes, and also those of the participants that have a whole.
So such components correspond one to one to the overlap classes of inhabited wholes and to the co-membership classes of
participants that have a whole.  An empty whole, or a participant without a whole, is a component by itself.

The bipartite relation `Step` is the same as `Cascade.Inquiry.EvidenceRestriction.StableDescent.Adj`, and lying in one
component here is `Cascade.Inquiry.EvidenceRestriction.StableDescent.Comp`, so these theorems also describe the components
used there.

Overlap stands to connection of wholes as links stand to reachability: a step need not be transitive, and its closure is
an equivalence, for wholes only on the inhabited ones (`Organization.Incidence.shareM_tc_equivalence`).  By analogy, an
empty whole added where some whole exists, which changes no positive existential sentence
(`Organization.Language.addWhole_posEx_iff`), is a presence that no query built from joins alone detects.

A route whose steps are links or co-memberships is a walk that uses links and passes through wholes (`linked_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.TwoSortedRoutes

open Relation _root_.Organization.Incidence

variable {M W : Type} {I : M → W → Prop}

theorem component_eq_iff {p q : M ⊕ W} :
    Quot.mk (Step I) p = Quot.mk (Step I) q ↔ p = q ∨ TransGen (Step I) p q := by
  have hs : Std.Symm (Step I) := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  rw [Quot.eq, EqvGen.eqvGen_eq_reflTransGen, reflTransGen_iff_eq_or_transGen, eq_comm]

theorem whole_component_eq_iff {w w' : W} :
    Quot.mk (Step I) (.inr w) = Quot.mk (Step I) (.inr w') ↔ w = w' ∨ TransGen (ShareM I) w w' := by
  rw [component_eq_iff, wholes_iff, Sum.inr.injEq]

theorem member_component_eq_iff {m m' : M} :
    Quot.mk (Step I) (.inl m) = Quot.mk (Step I) (.inl m') ↔ m = m' ∨ TransGen (ShareW I) m m' := by
  rw [component_eq_iff, members_iff, Sum.inl.injEq]

theorem components_with_edge :
    {c | ∃ p q, Step I p q ∧ Quot.mk (Step I) p = c} = (fun w => Quot.mk _ (.inr w)) '' {w | (fib I w).Nonempty} ∧
      {c | ∃ p q, Step I p q ∧ Quot.mk (Step I) p = c} =
        (fun m => Quot.mk _ (.inl m)) '' {m | (wholesOf I m).Nonempty} := by
  constructor <;> ext c <;> constructor
  · rintro ⟨m | w, m' | w', h, rfl⟩
    exacts [h.elim, ⟨w', ⟨m, h⟩, (Quot.sound h).symm⟩, ⟨w, ⟨m', h⟩, rfl⟩, h.elim]
  · rintro ⟨w, ⟨m, h⟩, rfl⟩
    exact ⟨.inr w, .inl m, h, rfl⟩
  · rintro ⟨m | w, m' | w', h, rfl⟩
    exacts [h.elim, ⟨m, ⟨w', h⟩, rfl⟩, ⟨m', ⟨w, h⟩, (Quot.sound h).symm⟩, h.elim]
  · rintro ⟨m, ⟨w, h⟩, rfl⟩
    exact ⟨.inl m, .inr w, h, rfl⟩

theorem even_length_iff {G : SimpleGraph (M ⊕ W)} (hG : G.Adj = Step I) {p q : M ⊕ W} (r : G.Walk p q) :
    Even r.length ↔ p.isLeft = q.isLeft := by
  let c : G.Coloring Bool := .mk Sum.isLeft fun {p q} h => by
    rw [hG] at h; rcases p with _ | _ <;> rcases q with _ | _ <;> simp_all [Step]
  exact (c.even_length_iff_congr r).trans Bool.eq_iff_iff.symm

theorem linked_iff (L : M → M → Prop) {m m' : M} :
    TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl m) (.inl m') ↔
      TransGen (fun x y => L x y ∨ ShareW I x y) m m' := by
  constructor
  · suffices H : ∀ p, TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl m) p →
        match p with
        | .inl m' => TransGen (fun x y => L x y ∨ ShareW I x y) m m'
        | .inr w => ∃ m', ReflTransGen (fun x y => L x y ∨ ShareW I x y) m m' ∧ I m' w from H (.inl m')
    intro p h
    induction h with
    | @single p h =>
      rcases p with m' | w <;> simp only [Relation.Map, Step, Sum.inl.injEq, reduceCtorEq] at h
      · exact .single (.inl (by simpa using h))
      · exact ⟨m, .refl, by simpa using h⟩
    | @tail p q _ h ih =>
      rcases p with a | w <;> rcases q with b | w' <;>
        simp only [Relation.Map, Step, Sum.inl.injEq, reduceCtorEq] at h
      · exact ih.tail (.inl (by simpa using h))
      · exact ⟨a, ih.to_reflTransGen, by simpa using h⟩
      · obtain ⟨a, ha, hw⟩ := ih
        exact .tail' ha (.inr ⟨w, hw, by simpa using h⟩)
      · simp at h
  · intro h
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ih.trans (step h)
where
  step {x y : M} (h : L x y ∨ ShareW I x y) :
      TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl x) (.inl y) :=
    h.elim (fun h => .single (.inr ⟨x, y, h, rfl, rfl⟩)) fun h => TransGen.mono (fun _ _ => .inl) _ _ (walk_of_shareW h)

end Cascade.Organization.Incidence.TwoSortedRoutes
