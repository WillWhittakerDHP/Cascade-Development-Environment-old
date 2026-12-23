import CascadeMemory.Inquiry.Threads
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# What can change the status of a line of inquiry

Of the endings of a line of inquiry (`Cascade.Inquiry.Ending`), being resolved and being bounded depend on the live
cases: a response is acceptable in all of them, or some of them form an obstruction to the tests held.  An observation
that narrows the live cases can only resolve or unblock, and a withdrawn ground that widens them can only do the
reverse (`status_of_subset`).  A change of the subject moves each live case, and can do any of the four
(`change_alters_status`); elapsed time counts as such a change when the cases move by a law, and otherwise leaves the
live cases as they are.  Whether an inquiry was handed on or just stopped is a fact about its record, which only the
inquirers' own acts alter.

Elapsed time alone also reopens an inquiry that is closed only while a survey covers the date asked about, but not one
whose coverage continues until something happens; an event after the survey ends that coverage too
(`continuing_ne_dated`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry

open _root_.Inquiry.Resolution Issues.MentionSome Settling.Obstructions.AccessWitness

variable {X Y ι O : Type}

/-- The live cases contain an obstruction to the tests in `A`, which is what a bounded inquiry reports as its block.
What it hands on is such an obstruction together with the access `A` tried.  Whoever resumes with finitely many further
tests, `A` being finite and there being a response, needs them to split every obstruction to `A` in `Γ`, not only the
one handed on (`Choice.Transversal.Allowance.settleable_union_iff_hits`,
`Choice.Transversal.breaking_some_obstructions_not_sufficient`). -/
def Blocked (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : Prop :=
  ∃ Δ ⊆ Γ, IsAObstruction R t A Δ

theorem status_of_subset {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ Γ' : Set X} (h : Γ ⊆ Γ') :
    (Γ' ∈ mentionSome R → Γ ∈ mentionSome R) ∧ (Blocked R t A Γ → Blocked R t A Γ') :=
  ⟨mentionSome_down R _ _ h, fun ⟨Δ, hΔ, ho⟩ => ⟨Δ, hΔ.trans h, ho⟩⟩

/- Cases `0` and `1` share a response and `2` needs another; no test is held.  The change `f` takes `1` to `2` and
`g` takes it back. -/
theorem change_alters_status :
    let R := fun (x : Fin 3) (y : Bool) => y = decide (x = 2)
    let t := fun (_ : Empty) (_ : Fin 3) => ()
    ∃ (Γ Γ' : Set (Fin 3)) (f g : Fin 3 → Fin 3), f '' Γ = Γ' ∧ g '' Γ' = Γ ∧
      Γ ∈ mentionSome R ∧ ¬ Blocked R t ∅ Γ ∧ Γ' ∉ mentionSome R ∧ Blocked R t ∅ Γ' := by
  intro R t
  have h : ({0, 1} : Set (Fin 3)) ∈ mentionSome R := ⟨false, by rintro _ (rfl | rfl) <;> decide⟩
  have h' : ({0, 2} : Set (Fin 3)) ∉ mentionSome R := by
    rintro ⟨y, hy⟩
    have := (hy 0 (by simp)).symm.trans (hy 2 (by simp))
    exact absurd this (by decide)
  exact ⟨{0, 1}, {0, 2}, ![0, 2, 2], ![0, 1, 1], by simp, by simp, h,
    fun ⟨Δ, hΔ, ho⟩ => ho.2.2 (mentionSome_down R _ _ hΔ h), h',
    {0, 2}, subset_rfl, ⟨0, by simp⟩, fun _ hi => hi.elim, h'⟩

/-- A survey at one of the dates `C` still covers date `v` if no consequential event, at a date in `E`, came after it
and by `v`.  The other reading of coverage is `v ∈ C`; which of the two an inquiry has to meet is supplied, not
derived. -/
def Continuing (C E : Set ℕ) (v : ℕ) : Prop := ∃ s ∈ C, s ≤ v ∧ ∀ e ∈ E, e ≤ v → e ≤ s

theorem Continuing.of_elapsed {C E : Set ℕ} {v w : ℕ} (h : Continuing C E v) (hvw : v ≤ w)
    (hE : ∀ e ∈ E, e ≤ w → e ≤ v) : Continuing C E w :=
  let ⟨s, hs, hsv, hev⟩ := h
  ⟨s, hs, hsv.trans hvw, fun e he hew => hev e he (hE e he hew)⟩

/- A survey at date `12`: with no event both readings of coverage hold at `12`, and at `13` only the continuing one; an
event at `13` ends that one too. -/
theorem continuing_ne_dated :
    let C : Set ℕ := {12}
    (Continuing C ∅ 12 ∧ 12 ∈ C) ∧ Continuing C ∅ 13 ∧ 13 ∉ C ∧ ¬ Continuing C {13} 13 :=
  ⟨⟨⟨12, rfl, le_rfl, fun _ h => h.elim⟩, rfl⟩, ⟨12, rfl, by decide, fun _ h => h.elim⟩, by simp,
    fun ⟨_, hs, _, he⟩ => absurd (hs ▸ he 13 rfl le_rfl) (by decide)⟩

end Cascade.Inquiry
