import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import Cascade.Answer.Field

/-!
# What a changed answer shows about its cause

An answer can change because evidence is added, because grounds are withdrawn or corrected, because another question
is asked, or because the same question is asked of a later date, at which the subject may have changed.  Added
evidence can only narrow the answer and withdrawn grounds can only widen it; every other cause is compatible with any
two nonempty answers (`changed_answer_fits`).

In the last two cases the grounds stay, so the old question about the old date still has the old answer; when the two
answers differ, this tells these cases from the others.  The old question about the later date tells the two from each
other: if only the question changed, it still has the old answer.  The grounds show that the subject changed when no
admitted history has the same value at both dates.  Disjoint answers always show it.  When the answers overlap they do
not, since the same two answers come from grounds with an admitted history without change; the grounds themselves may.  A
wider answer about the later date is likewise compatible with a subject that did not change (`wider_without_change`).

That a source is unreliable is a further explanation, about neither the subject nor the question.  A report and a later
finding that excludes what it said show that the subject changed or that the source was wrong, and do not say which;
if the subject is known not to have changed the source was unreliable, and if the source is relied on the subject
changed (`changed_or_unreliable`).

A report that the subject was changed can narrow the answer about the earlier date: it leaves that answer alone exactly
when the change could have been made from some admitted case of each answer (`earlier_answer_unchanged_iff`, for
grounds that otherwise speak only of the earlier date).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.AnswerChanges

open Cascade.Answer ChangeVersusRevision

variable {O W : Type}

/-- A case gives, in order, the answer to the first question at the first date, the answer to the first question at a
later date, and the answer to another question at the first date.  The answer to the first is `A` under the grounds
`Γ`; then the grounds are `Γ'`, the question asked is `q`, and the answer is `B`.  The relations are: added evidence;
withdrawn grounds; corrected grounds; another question, the answer to the first being the same at both dates;
the first question at the later date; and the same with some admitted history in which its answer does not change. -/
theorem changed_answer_fits {A B : Set O} (hA : A.Nonempty) (hB : B.Nonempty) :
    let first : O × O × O → O := Prod.fst
    let later : O × O × O → O := fun x => x.2.1
    let other : O × O × O → O := fun x => x.2.2
    let Fits (R : Set (O × O × O) → Set (O × O × O) → (O × O × O → O) → Prop) :=
      ∃ Γ Γ' q, R Γ Γ' q ∧ Field Γ first = A ∧ Field Γ' q = B
    (Fits (fun Γ Γ' q => Γ' ⊆ Γ ∧ q = first) ↔ B ⊆ A) ∧ (Fits (fun Γ Γ' q => Γ ⊆ Γ' ∧ q = first) ↔ A ⊆ B) ∧
      Fits (fun _ _ q => q = first) ∧
      Fits (fun Γ Γ' q => Γ' = Γ ∧ q = other ∧ ∀ x ∈ Γ, first x = later x) ∧
      Fits (fun Γ Γ' q => Γ' = Γ ∧ q = later) ∧
      (Fits (fun Γ Γ' q => Γ' = Γ ∧ q = later ∧ ∃ x ∈ Γ, first x = later x) ↔ (A ∩ B).Nonempty) := by
  intro first later other Fits
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h (C : Set O) : Field {x : O × O × O | x.1 ∈ C} first = C :=
    Set.ext fun c => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hc => ⟨((c, c, c) : O × O × O), hc, rfl⟩⟩
  have hl : Field {x : O × O × O | x.1 ∈ A ∧ x.2.1 ∈ B} first = A :=
    Set.ext fun c => ⟨by rintro ⟨x, hx, rfl⟩; exact hx.1, fun hc => ⟨(c, b, c), ⟨hc, hb⟩, rfl⟩⟩
  have hl' : Field {x : O × O × O | x.1 ∈ A ∧ x.2.1 ∈ B} later = B :=
    Set.ext fun c => ⟨by rintro ⟨x, hx, rfl⟩; exact hx.2, fun hc => ⟨(a, c, c), ⟨ha, hc⟩, rfl⟩⟩
  refine ⟨⟨?_, fun hs => ⟨{x | x.1 ∈ A}, {x | x.1 ∈ B}, _, ⟨fun _ hx => hs hx, rfl⟩, h A, h B⟩⟩,
    ⟨?_, fun hs => ⟨{x | x.1 ∈ A}, {x | x.1 ∈ B}, _, ⟨fun _ hx => hs hx, rfl⟩, h A, h B⟩⟩, ⟨_, _, _, rfl, h A, h B⟩,
    ⟨{x | x.1 ∈ A ∧ x.2.2 ∈ B ∧ x.1 = x.2.1}, _, _, ⟨rfl, rfl, fun _ hx => hx.2.2⟩, ?_, ?_⟩,
    ⟨_, _, _, ⟨rfl, rfl⟩, hl, hl'⟩, ?_, fun ⟨c, hcA, hcB⟩ =>
      ⟨{x | x.1 ∈ A ∧ x.2.1 ∈ B}, _, _, ⟨rfl, rfl, (c, c, c), ⟨hcA, hcB⟩, rfl⟩, hl, hl'⟩⟩
  · rintro ⟨Γ, Γ', q, ⟨hs, rfl⟩, rfl, rfl⟩; exact Set.image_mono hs
  · rintro ⟨Γ, Γ', q, ⟨hs, rfl⟩, rfl, rfl⟩; exact Set.image_mono hs
  · exact Set.ext fun c => ⟨by rintro ⟨x, hx, rfl⟩; exact hx.1, fun hc => ⟨(c, c, b), ⟨hc, hb, rfl⟩, rfl⟩⟩
  · exact Set.ext fun c => ⟨by rintro ⟨x, hx, rfl⟩; exact hx.2.1, fun hc => ⟨(a, a, c), ⟨ha, hc, rfl⟩, rfl⟩⟩
  · rintro ⟨Γ, _, _, ⟨rfl, rfl, x, hx, e⟩, rfl, rfl⟩
    exact ⟨first x, ⟨x, hx, rfl⟩, x, hx, e.symm⟩

/-- A case is a history, before and after, and whether the source is reliable.  If it is, its report that the earlier
value is in `R` holds; the later value is found in `C`. -/
theorem changed_or_unreliable {R C : Set O} (hR : R.Nonempty) (hC : C.Nonempty) (h : Disjoint R C) :
    let Γ : Set ((O × O) × Bool) := {x | (x.2 = true → x.1.1 ∈ R) ∧ x.1.2 ∈ C}
    let same : (O × O) × Bool → Prop := fun x => x.1.1 = x.1.2
    Field Γ Prod.snd = Set.univ ∧ Field Γ same = Set.univ ∧
      Field (Γ ∩ {x | same x}) Prod.snd = {false} ∧ Field (Γ ∩ {x | x.2 = true}) same = {False} := by
  intro Γ same
  obtain ⟨r, hr⟩ := hR
  obtain ⟨c, hc⟩ := hC
  have hrc : r ≠ c := fun e => Set.disjoint_left.1 h hr (e ▸ hc)
  have key : ∀ x ∈ Γ, x.2 = true → ¬ same x := fun x hx ht e => Set.disjoint_left.1 h (hx.1 ht) (e ▸ hx.2)
  refine ⟨Set.eq_univ_of_forall fun b => ⟨((r, c), b), ⟨fun _ => hr, hc⟩, rfl⟩,
    Set.eq_univ_of_forall fun p => ?_, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · by_cases hp : p
    · exact ⟨((c, c), false), ⟨by simp, hc⟩, by simp [same, hp]⟩
    · exact ⟨((r, c), true), ⟨fun _ => hr, hc⟩, by simp [same, hp, hrc]⟩
  · rintro _ ⟨x, ⟨hx, e⟩, rfl⟩
    exact Bool.eq_false_iff.2 fun ht => key x hx ht e
  · rintro _ rfl; exact ⟨((c, c), false), ⟨⟨by simp, hc⟩, rfl⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, ht⟩, rfl⟩; exact eq_false (key x hx ht)
  · rintro _ rfl; exact ⟨((r, c), true), ⟨⟨fun _ => hr, hc⟩, rfl⟩, eq_false hrc⟩

/-- The earlier value `a` stays settled and the history `(a, a)`, in which nothing changed, is possible before and after
the later report is withdrawn; so is, afterwards, a change to any value of the wider answer. -/
theorem wider_without_change {A B : Set O} (h : A ⊆ B) {a : O} (ha : a ∈ A) :
    ∃ Γ Γ' : Set (O × O), Γ ⊆ Γ' ∧ Field Γ Prod.snd = A ∧ Field Γ' Prod.snd = B ∧ Field Γ Prod.fst = {a} ∧
      Field Γ' Prod.fst = {a} ∧ (a, a) ∈ Γ ∧ ∀ b ∈ B, (a, b) ∈ Γ' :=
  ⟨({a} : Set O) ×ˢ A, ({a} : Set O) ×ˢ B, Set.prod_mono_right h, Set.snd_image_prod ⟨a, rfl⟩ A, Set.snd_image_prod ⟨a, rfl⟩ B,
    Set.fst_image_prod ({a} : Set O) ⟨a, ha⟩, Set.fst_image_prod ({a} : Set O) ⟨a, h ha⟩, ⟨rfl, ha⟩, fun _ hb => ⟨rfl, hb⟩⟩

/-- `τ` is the reported change, from the earlier to the later condition. -/
theorem earlier_answer_unchanged_iff (τ : W → W → Prop) (A : Set W) (q : W → O) :
    Field (lawful τ ∩ before A) (q ∘ Prod.fst) = Field A q ↔ ∀ w ∈ A, ∃ v ∈ A, q v = q w ∧ ∃ v', τ v v' := by
  constructor
  · intro h w hw
    obtain ⟨⟨v, v'⟩, ⟨hτ, hv⟩, e⟩ := h.ge ⟨w, hw, rfl⟩
    exact ⟨v, hv, e, v', hτ⟩
  · refine fun h => Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x.1, hx.2, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, e, v', hτ⟩ := h w hw
      exact ⟨(v, v'), ⟨hτ, hv⟩, e⟩

/-- A report that a leak (`true`) was repaired settles that there was one. -/
theorem repair_settles_past :
    Field (lawful (fun w w' : Bool => w = true ∧ w' = false) ∩ before Set.univ) Prod.fst = {true} := by
  ext b; cases b <;> simp [Cascade.Answer.Field, lawful, before]

end Cascade.Inquiry.Revision.AnswerChanges
