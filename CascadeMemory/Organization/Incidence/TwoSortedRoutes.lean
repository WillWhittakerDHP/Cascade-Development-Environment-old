import Organization.Incidence
import Mathlib.Logic.Relation

/-!
# Walks that alternate between participants and wholes

An incidence `I : M → W → Prop` is walked on `M ⊕ W`, in nonempty walks.  The theorems relate such walks to the two
projections `Organization.Incidence.ShareW` and `Organization.Incidence.ShareM`.  The projections decide connection
within either sort; `Examples.Swapped.projections_miss_mixed` shows that they do not decide it between the sorts.
-/

namespace Cascade.Organization.Incidence.TwoSortedRoutes

open Relation _root_.Organization.Incidence

/-- One step between a participant and a whole, in either direction.  Two participants, or two wholes, are
never one step apart. -/
def Step {M W : Type*} (I : M → W → Prop) : M ⊕ W → M ⊕ W → Prop
  | .inl m, .inr w => I m w
  | .inr w, .inl m => I m w
  | _, _ => False

variable {M W : Type} {I : M → W → Prop}

theorem walk_of_shareW {m m' : M} (h : ShareW I m m') : TransGen (Step I) (.inl m) (.inl m') :=
  let ⟨w, h1, h2⟩ := h
  .tail (.single (show Step I (.inl m) (.inr w) from h1)) (show Step I (.inr w) (.inl m') from h2)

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

theorem members_iff {m m' : M} : TransGen (Step I) (.inl m) (.inl m') ↔ TransGen (ShareW I) m m' := by
  refine ⟨from_member, fun h => ?_⟩
  induction h with
  | single h => exact walk_of_shareW h
  | tail _ h ih => exact ih.trans (walk_of_shareW h)

theorem member_whole_iff {m : M} {w : W} :
    TransGen (Step I) (.inl m) (.inr w) ↔ ∃ m', ReflTransGen (ShareW I) m m' ∧ I m' w := by
  refine ⟨from_member, fun ⟨m', h, hw⟩ => ?_⟩
  have hs : Step I (.inl m') (.inr w) := hw
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact .single hs
  · exact (members_iff.2 h).tail hs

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

theorem member_self_iff {m : M} : TransGen (Step I) (.inl m) (.inl m) ↔ ∃ w, I m w := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => walk_of_shareW ⟨w, h, h⟩⟩
  obtain ⟨p, h, _⟩ := TransGen.head'_iff.1 h
  rcases p with m' | w
  · exact h.elim
  · exact ⟨w, h⟩

theorem whole_self_iff {w : W} : TransGen (Step I) (.inr w) (.inr w) ↔ ∃ m, I m w := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => wholes_iff.2 (.single ⟨m, h, h⟩)⟩
  obtain ⟨p, h, _⟩ := TransGen.head'_iff.1 h
  rcases p with m | w'
  · exact ⟨m, h⟩
  · exact h.elim

namespace Examples.Swapped

def I₁ (m w : Bool) : Prop := m = w
def I₂ (m w : Bool) : Prop := m = !w

theorem projections_miss_mixed :
    (∀ a b, ShareW I₁ a b ↔ ShareW I₂ a b) ∧ (∀ a b, ShareM I₁ a b ↔ ShareM I₂ a b) ∧
      TransGen (Step I₁) (.inl true) (.inr true) ∧ ¬ TransGen (Step I₂) (.inl true) (.inr true) := by
  have s2 : ∀ a b, ShareW I₂ a b → a = b := by
    rintro a b ⟨w, h1, h2⟩
    exact h1.trans h2.symm
  refine ⟨?_, ?_, member_whole_iff.2 ⟨true, .refl, rfl⟩, ?_⟩
  · intro a b
    unfold ShareW I₁ I₂
    revert a b
    decide
  · intro a b
    unfold ShareM I₁ I₂
    revert a b
    decide
  · intro h
    obtain ⟨m, h, hw⟩ := member_whole_iff.1 h
    have key : ∀ z, ReflTransGen (ShareW I₂) true z → z = true := by
      intro z h
      induction h with
      | refl => rfl
      | tail _ h ih => exact (s2 _ _ h).symm.trans ih
    obtain rfl := key _ h
    exact absurd hw (by simp [I₂])

end Examples.Swapped

end Cascade.Organization.Incidence.TwoSortedRoutes
