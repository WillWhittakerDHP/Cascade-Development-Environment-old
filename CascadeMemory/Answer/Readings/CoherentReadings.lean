import Cascade.Assembly
import Cascade.Answer.Field

/-!
# Two records read under one convention

A record may admit several readings, and reading `r` leaves the situations `ι r`.  When two records are read
by one convention, only certain pairs of readings go together: `C ⊆ ρ₁ × ρ₂`.  Reading them **jointly** keeps
that; reading them **separately** keeps for each record only the situations left by some reading it can have.

* `joint_subset_separate`: separate reading never excludes too much.
* `joint_eq_separate_iff`: it loses nothing, whatever the readings leave, **iff** the coherent pairs are a
  product (`Cascade.Assembly.Rect`).  For given readings the two may agree without this.
* `Examples.SharedLabel.answers_differ`: exchanging which pairs are coherent leaves each record's separate
  content as it was and reverses a settled answer.  What a record contributes separately does not say what it
  contributes jointly.
* `Examples.SharedLabel.separate_hides_inconsistency`: separate reading can leave situations when joint
  reading leaves none.

Which pairs of readings are coherent is supplied; nothing here says what warrants it.
-/

namespace Cascade.Answer.Readings.CoherentReadings

open Cascade.Assembly

section General
variable {M ρ₁ ρ₂ : Type}

/-- The situations left when the two records are read by a coherent pair of readings. -/
def joint (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) : Set M :=
  {m | ∃ r ∈ C, m ∈ ι₁ r.1 ∧ m ∈ ι₂ r.2}

/-- The situations left when each record is read by some reading it has in a coherent pair. -/
def separate (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) : Set M :=
  {m | (∃ r ∈ C, m ∈ ι₁ r.1) ∧ ∃ r ∈ C, m ∈ ι₂ r.2}

theorem joint_subset_separate (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) :
    joint C ι₁ ι₂ ⊆ separate C ι₁ ι₂ :=
  fun _ ⟨r, hr, h1, h2⟩ => ⟨⟨r, hr, h1⟩, r, hr, h2⟩

end General

/-- **Separate reading loses nothing, whatever the readings leave, iff the coherent pairs are a product.** -/
theorem joint_eq_separate_iff {ρ₁ ρ₂ : Type} (C : Set (ρ₁ × ρ₂)) :
    (∀ (M : Type) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M), joint C ι₁ ι₂ = separate C ι₁ ι₂) ↔ Rect C := by
  constructor
  · intro h
    -- let a situation be a pair of readings, each record leaving the situations that carry its reading
    have key : ∀ a b a' b', (a, b) ∈ C → (a', b') ∈ C → (a, b') ∈ C := by
      intro a b a' b' h1 h2
      have : (a, b') ∈ separate C (fun r => {m : ρ₁ × ρ₂ | m.1 = r}) (fun r => {m | m.2 = r}) :=
        ⟨⟨_, h1, rfl⟩, _, h2, rfl⟩
      rw [← h] at this
      obtain ⟨⟨r, r'⟩, hr, e1, e2⟩ := this
      obtain rfl : a = r := e1
      obtain rfl : b' = r' := e2
      exact hr
    rw [rect_iff_product]
    ext ⟨a, b⟩
    refine ⟨fun h => ⟨⟨_, h, rfl⟩, _, h, rfl⟩, ?_⟩
    rintro ⟨⟨⟨a', b'⟩, h1, rfl⟩, ⟨⟨a'', b''⟩, h2, rfl⟩⟩
    exact key _ _ _ _ h1 h2
  · intro hC M ι₁ ι₂
    refine (joint_subset_separate C ι₁ ι₂).antisymm ?_
    rintro m ⟨⟨⟨a, b⟩, h1, hm1⟩, ⟨⟨a', b'⟩, h2, hm2⟩⟩
    rw [rect_iff_product] at hC
    refine ⟨(a, b'), ?_, hm1, hm2⟩
    rw [hC]
    exact ⟨⟨_, h1, rfl⟩, _, h2, rfl⟩

namespace Examples.SharedLabel

/-- A situation is a pair of values.  Each record reports one value under a label that may be inverted. -/
def ι₁ (inverted : Bool) : Set (Bool × Bool) := {m | m.1 = inverted}
/-- The second record, likewise. -/
def ι₂ (inverted : Bool) : Set (Bool × Bool) := {m | m.2 = inverted}

/-- One convention for both labels. -/
def same : Set (Bool × Bool) := {r | r.1 = r.2}
/-- Opposite conventions. -/
def opposite : Set (Bool × Bool) := {r | r.1 = !r.2}

/-- Do the two values agree? -/
def agree (m : Bool × Bool) : Bool := m.1 == m.2

/-- **The same separate content, opposite settled answers.** -/
theorem answers_differ :
    separate same ι₁ ι₂ = separate opposite ι₁ ι₂ ∧
      Field.Determined (joint same ι₁ ι₂) agree true ∧
      Field.Determined (joint opposite ι₁ ι₂) agree false := by
  refine ⟨?_, ⟨⟨(true, true), (true, true), rfl, rfl, rfl⟩, ?_⟩,
    ⟨⟨(true, false), (true, false), rfl, rfl, rfl⟩, ?_⟩⟩
  · ext ⟨a, b⟩
    exact ⟨fun _ => ⟨⟨(a, !a), (Bool.not_not a).symm, rfl⟩, (!b, b), rfl, rfl⟩,
      fun _ => ⟨⟨(a, a), rfl, rfl⟩, (b, b), rfl, rfl⟩⟩
  · rintro ⟨a, b⟩ ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = r' := hr
    obtain rfl : a = r := h1
    obtain rfl : b = a := h2
    exact beq_self_eq_true _
  · rintro ⟨a, b⟩ ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = !r' := hr
    obtain rfl : a = !r' := h1
    obtain rfl : b = r' := h2
    cases b <;> rfl

/-- **Separate reading can hide an inconsistency**: one value, reported by both records under opposite
conventions, with one reading each time that fits. -/
theorem separate_hides_inconsistency :
    joint opposite (fun r => {m : Bool | m = r}) (fun r => {m | m = r}) = ∅ ∧
      (separate opposite (fun r => {m : Bool | m = r}) (fun r => {m | m = r})).Nonempty := by
  constructor
  · ext m
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = !r' := hr
    obtain rfl : m = !r' := h1
    exact absurd h2 (by cases r' <;> simp)
  · exact ⟨true, ⟨(true, false), rfl, rfl⟩, (false, true), rfl, rfl⟩

end Examples.SharedLabel

end Cascade.Answer.Readings.CoherentReadings
