import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Histories.Edits.LeviIdentity

/-!
# Correction as an operation on families

Correcting an active entry restricts the family of the other active entries by the new content (`fam_correct`).  So the
criterion of `Histories.Edits.ExactConditions.correction_isLevi_iff` applies to inquiries (`correct_isLevi_iff`): over
the natural numbers, correcting a sole entry `m ≤ 7` to `m ≥ 3` is not a contraction by the negated new content followed
by expansion, since the two contents are compatible and the new one does not imply the old.

Nor is correction any other operation on the family.  Even when no entry rests on another, the family, the old content
and the new content do not determine the corrected family (`correct_not_on_families`); in particular it is not a
contraction of the family by the old content followed by expansion by the new.  The contraction has to act on the
entries.  When entries do rest on the corrected one, the result depends also on a policy for them
(`Histories.Edits.Correct.correction_needs_policy`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Cascade.Family Histories.Edits.ExactConditions

variable {M Tok : Type} [DecidableEq Tok]

theorem fam_correct (I : Inquiry M Tok) {t : Tok} (ht : t ∈ I.active) (c : M → Prop) :
    (I.correct t c).fam = restrict { I with active := I.active \ {t} }.fam c := by
  ext m
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, fun p hp => ?_⟩, by simpa [Inquiry.correct] using h t ht⟩
    simpa [Inquiry.correct, Function.update_of_ne hp.2] using h p hp.1
  · rintro ⟨⟨hb, h⟩, hc⟩
    refine ⟨hb, fun p hp => ?_⟩
    by_cases e : p = t
    · subst e; simpa [Inquiry.correct] using hc
    · simpa [Inquiry.correct, Function.update_of_ne e] using h p ⟨hp, e⟩

theorem correct_isLevi_iff (I : Inquiry M Tok) {t : Tok} (ht : t ∈ I.active) (c : M → Prop) :
    let Γ₀ := { I with active := I.active \ {t} }.fam
    (∃ Δ, IsContraction I.fam (fun m => ¬ c m) Δ ∧ restrict Δ c = (I.correct t c).fam) ↔
      ((∃ m, c m) → ∃ m ∈ Γ₀, c m) ∧ ((∃ m ∈ Γ₀, I.content t m ∧ c m) → ∀ m ∈ Γ₀, c m → I.content t m) := by
  intro Γ₀
  have h : I.fam = restrict Γ₀ (I.content t) := by
    simpa [Inquiry.correct] using fam_correct I ht (I.content t)
  rw [h, fam_correct I ht]
  exact correction_isLevi_iff Γ₀ _ c

/-- One entry `m = 7` and two independent ones have the same family.  Correcting one entry to `m = 3` gives `{3}` in the
first case and the empty family in the second. -/
theorem correct_not_on_families :
    ¬ ∃ F : Set ℕ → (ℕ → Prop) → (ℕ → Prop) → Set ℕ, ∀ (I : Inquiry ℕ (Fin 2)) (c : ℕ → Prop),
      (∀ t s, ¬ I.rests t s) → 0 ∈ I.active → (I.correct 0 c).fam = F I.fam (I.content 0) c := by
  rintro ⟨F, h⟩
  let I (A : Set (Fin 2)) : Inquiry ℕ (Fin 2) := ⟨.univ, fun _ m => m = 7, fun _ _ => False, A⟩
  have e : (I {0}).fam = (I .univ).fam := by ext m; simp [I, Inquiry.fam, Support.fam]
  have h1 := h (I {0}) (· = 3) (fun _ _ => id) rfl
  rw [e] at h1
  have h3 := h1.trans (h (I .univ) (· = 3) (fun _ _ => id) trivial).symm
  have h4 : (3 : ℕ) ∈ ((I {0}).correct 0 (· = 3)).fam := by simp [I, Inquiry.fam, Inquiry.correct, Support.fam]
  rw [h3] at h4
  simpa [Inquiry.correct, I, Function.update_apply] using h4.2 1 trivial

end Cascade.Inquiry.Revision
