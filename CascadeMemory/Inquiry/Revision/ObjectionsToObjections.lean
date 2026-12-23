import CascadeMemory.Inquiry.Revision.Justification

/-!
# Objections that are themselves open to objection

An objection may be answered by a further objection.  Which entries objections are directed at is supplied; from this
the standing of each follows (`Judged`, `status`): an entry falls to an objection that stands, and stands when every
objection to it falls.  An entry with one objector stands exactly when the objector falls (`judged_sole_iff`).  So an
unanswered objection to the objector reinstates the entry, and the objector regains force when that further objection is
itself answered.  Two objections that answer only each other settle nothing (`not_judged_mutual`), and then the policy
decides whether their targets are kept: the skeptical one keeps what stands, the credulous one what does not fall
(`keeps_status_iff`).

With `envObj` these statuses act on the asserted entries of a record with justifications and contents, so on one record an
objection that stands does what withdrawing the entry does (`objection_is_withdrawal`), and answering it does what
re-admission does (`readmit_restores`).  A correction changes the content instead, and what it does to the
entries derived from the corrected one needs a further policy (`Histories.Edits.Correct.correction_needs_policy`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

variable {Tok : Type} (A : Tok → Tok → Prop)

/-- `A s t`: entry `s` objects to entry `t`.  `Judged A true t`: `t` stands against the objections; `Judged A false t`: it
falls.  Neither holds when the objections do not settle it, as when two of them answer only each other. -/
inductive Judged : Bool → Tok → Prop
  | stands {t : Tok} : (∀ s, A s t → Judged false s) → Judged true t
  | falls {s t : Tok} : A s t → Judged true s → Judged false t

variable {A}

theorem Judged.unique {b : Bool} {t : Tok} (h : Judged A b t) : ¬ Judged A (!b) t := by
  induction h with
  | stands _ ih => rintro (_ | ⟨hs, h⟩); exact ih _ hs h
  | falls hs _ ih => rintro (h | _); exact ih (h _ hs)

open Classical in
/-- The standing of the objections against `t`: defeated when `t` stands although objected to, upheld when `t` falls. -/
noncomputable def status (A : Tok → Tok → Prop) (t : Tok) : Status :=
  if ∀ s, ¬ A s t then .none else if Judged A true t then .defeated else if Judged A false t then .upheld
  else .unresolved

theorem keeps_status_iff {t : Tok} :
    (keeps true (status A t) ↔ Judged A true t) ∧ (keeps false (status A t) ↔ ¬ Judged A false t) := by
  by_cases h0 : ∀ s, ¬ A s t
  · have h : Judged A true t := .stands fun s hs => absurd hs (h0 s)
    simpa [status, h0, keeps, h] using h.unique
  · by_cases h : Judged A true t
    · simpa [status, h0, keeps, h] using h.unique
    · by_cases h' : Judged A false t <;> simp [status, h0, keeps, h, h']

/-- A sole objector `s`. -/
theorem judged_sole_iff {s t : Tok} (h : ∀ u, A u t ↔ u = s) {b : Bool} : Judged A b t ↔ Judged A (!b) s := by
  constructor
  · rintro (H | ⟨hu, H⟩)
    · exact H s ((h s).2 rfl)
    · exact (h _).1 hu ▸ H
  · intro H
    cases b
    · exact .falls ((h s).2 rfl) H
    · exact .stands fun u hu => (h u).1 hu ▸ H

theorem not_judged_mutual {s u : Tok} (hs : ∀ v, A v s ↔ v = u) (hu : ∀ v, A v u ↔ v = s) {b : Bool} :
    ¬ Judged A b s := by
  suffices ∀ t, Judged A b t → t ≠ s ∧ t ≠ u from fun h => (this s h).1 rfl
  intro t h
  induction h with
  | @stands t _ ih => exact ⟨fun e => (ih u (e ▸ (hs u).2 rfl)).2 rfl, fun e => (ih s (e ▸ (hu s).2 rfl)).1 rfl⟩
  | @falls v t hv _ ih => exact ⟨fun e => ih.2 ((hs v).1 (e ▸ hv)), fun e => ih.1 ((hu v).1 (e ▸ hv))⟩

end Cascade.Inquiry.Revision.Justification
