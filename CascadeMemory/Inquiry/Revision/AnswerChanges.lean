import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import Cascade.Answer.Field

/-!
# What a changed answer shows about its cause

An answer can change because evidence is added, because grounds are withdrawn or corrected, because another question
is asked, or because the same question is asked of a later date, at which the subject may have changed.  Added
evidence can only narrow the answer and withdrawn grounds can only widen it; every other cause is compatible with any
two nonempty answers (`changed_answer_fits`).  In the last two cases the grounds stay, so the old question about the
old date still has the old answer; when the two answers differ, this tells these cases from the others.

A wider answer about the later date is compatible with a subject that did not change (`wider_without_change`).  A
report that the subject was changed can narrow the answer about the earlier date: it leaves that answer alone exactly
when the change could have been made from some admitted case of each answer (`earlier_answer_unchanged_iff`, for
grounds that otherwise speak only of the earlier date).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.AnswerChanges

open Cascade.Answer ChangeVersusRevision

variable {O W : Type}

/-- A case gives the answers to two questions, or to one question at two dates.  The answer to the first is `A` under the
grounds `Γ`; then the grounds are `Γ'`, the question asked is `q`, and the answer is `B`.  The four relations are: added
evidence, withdrawn grounds, corrected grounds, and another question or date. -/
theorem changed_answer_fits {A B : Set O} (hA : A.Nonempty) (hB : B.Nonempty) :
    let Fits (R : Set (O × O) → Set (O × O) → (O × O → O) → Prop) :=
      ∃ Γ Γ' q, R Γ Γ' q ∧ Field Γ Prod.fst = A ∧ Field Γ' q = B
    (Fits (fun Γ Γ' q => Γ' ⊆ Γ ∧ q = Prod.fst) ↔ B ⊆ A) ∧ (Fits (fun Γ Γ' q => Γ ⊆ Γ' ∧ q = Prod.fst) ↔ A ⊆ B) ∧
      Fits (fun _ _ q => q = Prod.fst) ∧ Fits fun Γ Γ' _ => Γ' = Γ := by
  have h {C D : Set O} (hD : D.Nonempty) : Field (C ×ˢ D) Prod.fst = C := Set.fst_image_prod C hD
  refine ⟨⟨?_, fun hs => ⟨A ×ˢ A, B ×ˢ A, _, ⟨Set.prod_mono_left hs, rfl⟩, h hA, h hA⟩⟩,
    ⟨?_, fun hs => ⟨A ×ˢ A, B ×ˢ A, _, ⟨Set.prod_mono_left hs, rfl⟩, h hA, h hA⟩⟩,
    ⟨A ×ˢ A, B ×ˢ A, _, rfl, h hA, h hA⟩, ⟨A ×ˢ B, _, Prod.snd, rfl, h hB, Set.snd_image_prod hA B⟩⟩ <;>
  · rintro ⟨Γ, Γ', q, ⟨hs, rfl⟩, rfl, rfl⟩; exact Set.image_mono hs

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
