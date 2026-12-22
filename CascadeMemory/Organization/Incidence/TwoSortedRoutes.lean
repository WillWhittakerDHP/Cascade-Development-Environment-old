import Organization.Incidence
import Mathlib.Logic.Relation

/-!
# Routes that alternate between participants and wholes

An incidence `I : M → W → Prop` can be walked: from a participant to a whole it belongs to, from a whole to
one of its participants.  The walk lives on `M ⊕ W`.

* `members_iff`, `wholes_iff`: a nonempty walk between two participants is a nonempty chain of shared
  wholes, and between two wholes a nonempty chain of shared participants.
* `member_whole_iff`: from a participant to a whole, a chain of shared wholes, possibly empty, and then
  membership.

The two projections `Organization.Incidence.ShareW` and `ShareM` therefore lose nothing about connection.
They lose which whole or participant made it.  All three statements concern nonempty walks: a participant
in no whole, or a whole with no participant, reaches nothing, itself included
(`self_iff`), whereas a reflexive closure would connect it to itself.
-/

namespace Cascade.Organization.Incidence.TwoSortedRoutes

open Relation _root_.Organization.Incidence

variable {M W : Type} (I : M → W → Prop)

/-- One step between a participant and a whole, in either direction.  Two participants, or two wholes, are
never one step apart. -/
def Step : M ⊕ W → M ⊕ W → Prop
  | .inl m, .inr w => I m w
  | .inr w, .inl m => I m w
  | _, _ => False

variable {I}

theorem walk_of_shareW {m m' : M} (h : ShareW I m m') : TransGen (Step I) (.inl m) (.inl m') :=
  let ⟨w, h1, h2⟩ := h
  .tail (.single (show Step I (.inl m) (.inr w) from h1)) (show Step I (.inr w) (.inl m') from h2)

/-- What a walk from the participant `m` amounts to at its other end. -/
theorem from_member {m : M} {p : M ⊕ W} (h : TransGen (Step I) (.inl m) p) :
    match p with
    | .inl m' => TransGen (ShareW I) m m'
    | .inr w => ∃ m', ReflTransGen (ShareW I) m m' ∧ I m' w := by
  induction h with
  | @single p h =>
    rcases p with m' | w
    · exact h.elim
    · exact ⟨m, .refl, h⟩
  | @tail p q _ h ih =>
    rcases p with m' | w <;> rcases q with m'' | w'
    · exact h.elim
    · exact ⟨m', ih.to_reflTransGen, h⟩
    · obtain ⟨m', h1, h2⟩ := ih
      exact .tail' h1 ⟨w, h2, h⟩
    · exact h.elim

/-- **Walks between participants are chains of shared wholes.** -/
theorem members_iff {m m' : M} : TransGen (Step I) (.inl m) (.inl m') ↔ TransGen (ShareW I) m m' := by
  refine ⟨from_member, fun h => ?_⟩
  induction h with
  | single h => exact walk_of_shareW h
  | tail _ h ih => exact ih.trans (walk_of_shareW h)

/-- **Walks from a participant to a whole**: shared wholes, then membership. -/
theorem member_whole_iff {m : M} {w : W} :
    TransGen (Step I) (.inl m) (.inr w) ↔ ∃ m', ReflTransGen (ShareW I) m m' ∧ I m' w := by
  refine ⟨from_member, fun ⟨m', h, hw⟩ => ?_⟩
  have hs : Step I (.inl m') (.inr w) := hw
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact .single hs
  · exact (members_iff.2 h).tail hs

/-- **Walks between wholes are chains of shared participants**: the same theorem for the dual incidence. -/
theorem wholes_iff {w w' : W} : TransGen (Step I) (.inr w) (.inr w') ↔ TransGen (ShareM I) w w' := by
  have swap : ∀ p q, Step I p q → Step (fun w m => I m w) p.swap q.swap := by
    rintro (_ | _) (_ | _) h <;> exact h
  have swap' : ∀ p q, Step (fun w m => I m w) p q → Step I p.swap q.swap := by
    rintro (_ | _) (_ | _) h <;> exact h
  have e : ∀ a b, ShareW (fun w m => I m w) a b ↔ ShareM I a b := fun a b => shareW_dual I a b
  have key := members_iff (I := fun w m => I m w) (m := w) (m' := w')
  constructor
  · intro h
    exact TransGen.mono (fun a b => (e a b).1) _ _ (key.1 (h.lift Sum.swap swap))
  · intro h
    exact (key.2 (TransGen.mono (fun a b => (e a b).2) _ _ h)).lift Sum.swap swap'

/-- A participant returns to itself by a nonempty walk iff it belongs to some whole. -/
theorem self_iff {m : M} : TransGen (Step I) (.inl m) (.inl m) ↔ ∃ w, I m w := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => walk_of_shareW ⟨w, h, h⟩⟩
  obtain ⟨p, h, _⟩ := TransGen.head'_iff.1 h
  rcases p with m' | w
  · exact h.elim
  · exact ⟨w, h⟩

end Cascade.Organization.Incidence.TwoSortedRoutes
