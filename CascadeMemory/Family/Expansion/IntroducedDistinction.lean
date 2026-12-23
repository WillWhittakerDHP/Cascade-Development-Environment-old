import Cascade.Family
import Cascade.Supply
import Organization.Incidence
import CascadeMemory.Answer.Polar.Statuses

/-!
# Introducing a distinction: the regularity law and the no-information law

Adding a distinction that only adds information within a fixed joint family leaves every settled verdict of an old
question settled the same way.  Let `π : M' → M` take each new situation to the old one it refines.  The laws hold for
questions with any answer type:

* `Cascade.Supply.restricting_iff`, `determined_of_restricting` — the regularity law.  When every new situation
  projects to an old one (`Cascade.Supply.Restricting Γ Γ' π`), no answer is added, and a settled answer stays
  settled as long as some situation remains.
* `Cascade.Supply.conservative_iff` — the no-information law: every question read through `π` keeps its field iff
  `π '' Γ' = Γ`, i.e. iff `Restricting ∧ CoversOld` (`image_eq_iff_restricting_covers`).
* `polar_fields_eq_iff_image` — yes/no questions already suffice, and `Restricting` need **not** be assumed:
  it follows.
* `statuses_iff_image` — the same with the four statuses of a yes/no question (inconsistent, entailed, excluded,
  mixed) in place of its field.
* The relational form, for a relation `ρ` between new and old situations with the image
  `Organization.Incidence.exImg ρ Γ'` in place of `π '' Γ'`: the related old situations answer every question as the
  old family does iff they are the old family (`Cascade.Answer.Field.eq_iff_forall`); if all of them are admissible, no
  answer is added (`Cascade.Answer.Field.mono`); and images compose (`img_comp`).
* `expand_restricting` — introducing a distinction with constraint `I` is `Cascade.Family.expand`; the no-information
  law there is `Cascade.Family.expand_all_questions_iff`: every old question keeps its field iff every old situation
  admits some answer of the introduced distinction.
* `witnessed_fields_iff` — witnessing the answer `r` of the introduced distinction keeps every field iff
  every old situation admits `r`.

Necessity needs all questions: one fixed question may keep its field although the family changes
(`Cascade.Answer.Field.fixed_question_blind`, `Cascade.Family.expand_fixed_not_necessary`).
-/

namespace Cascade.Family.Expansion
open Cascade.Answer Cascade.Family Answer.Polar.Statuses
open Cascade.Supply (Restricting)

variable {M M' A : Type} {π : M' → M} {Γ : Set M} {Γ' : Set M'}

/-- Every old situation has a new one above it.  An intervention that inserts
something new enlarges the carrier, `π` forgetting what was inserted; this is the check it owes besides `Restricting`,
and for an insertion described by its interpretations it says that every old situation has one
(`Cascade.Supply.expand_conservative_iff`). -/
def CoversOld (π : M' → M) (Γ : Set M) (Γ' : Set M') : Prop := ∀ s, s ∈ Γ → ∃ t, t ∈ Γ' ∧ π t = s

theorem image_eq_iff_restricting_covers :
    π '' Γ' = Γ ↔ Restricting Γ Γ' π ∧ CoversOld π Γ Γ' := Set.Subset.antisymm_iff

/-- **A settled answer stays settled the same way**, as long as some situation remains. -/
theorem determined_of_restricting (h : Restricting Γ Γ' π) (hne : Γ'.Nonempty) {q : M → A} {a : A}
    (hd : Field.Determined Γ q a) : Field.Determined Γ' (q ∘ π) a :=
  ⟨hne, fun t ht => hd.2 (π t) (h (Set.mem_image_of_mem π ht))⟩

/-- **Yes/no questions suffice, and nothing need be assumed about the projection.** -/
theorem polar_fields_eq_iff_image :
    (∀ φ : M → Prop, Field Γ' (φ ∘ π) = Field Γ φ) ↔ π '' Γ' = Γ := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      have hmem : (True : Prop) ∈ Field Γ' ((fun s => s = π t) ∘ π) := ⟨t, ht, eq_true rfl⟩
      rw [h] at hmem
      obtain ⟨s, hs, he⟩ := hmem
      have : s = π t := of_eq_true he
      exact this ▸ hs
    · intro s hs
      have hmem : (True : Prop) ∈ Field Γ (fun s' => s' = s) := ⟨s, hs, eq_true rfl⟩
      rw [← h] at hmem
      obtain ⟨t, ht, he⟩ := hmem
      exact ⟨t, ht, of_eq_true he⟩
  · intro h φ
    rw [Field.comp, h]

theorem statuses_iff_image :
    (∀ φ : M → Prop, (Inconsistent Γ ↔ Inconsistent Γ') ∧ (Entailed Γ φ ↔ Entailed Γ' (φ ∘ π)) ∧
        (Excluded Γ φ ↔ Excluded Γ' (φ ∘ π)) ∧ (Mixed Γ φ ↔ Mixed Γ' (φ ∘ π))) ↔ π '' Γ' = Γ := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      -- the question "is the situation π t?" is not excluded above, so it is not excluded below
      by_contra hnot
      have hne : ∃ m, m ∈ Γ := by
        by_contra hemp
        exact ((h fun _ => True).1.1 hemp) ⟨t, ht⟩
      have hex : Excluded Γ (fun s => s = π t) := ⟨hne, fun s hs he => hnot (he ▸ hs)⟩
      exact ((h _).2.2.1.1 hex).2 t ht rfl
    · intro s hs
      by_contra hnot
      have hne : ∃ t, t ∈ Γ' := by
        by_contra hemp
        exact ((h fun _ => True).1.2 hemp) ⟨s, hs⟩
      have hex : Excluded Γ' ((fun s' => s' = s) ∘ π) := ⟨hne, fun t ht he => hnot ⟨t, ht, he⟩⟩
      exact ((h _).2.2.1.2 hex).2 s hs rfl
  · intro h φ
    have hf : Field Γ φ = Field Γ' (φ ∘ π) := by rw [Field.comp, h]
    exact statuses_eq_of_field_eq hf

/-! ## The relational form -/

open Organization.Incidence (exImg)

theorem img_comp {M'' : Type} (ρ : M' → M → Prop) (ρ' : M'' → M' → Prop) (Γ'' : Set M'') :
    exImg (fun u s => ∃ t, ρ' u t ∧ ρ t s) Γ'' = exImg ρ (exImg ρ' Γ'') := by
  ext s
  constructor
  · rintro ⟨u, hu, t, hut, hts⟩; exact ⟨t, ⟨u, hu, hut⟩, hts⟩
  · rintro ⟨t, ⟨u, hu, hut⟩, hts⟩; exact ⟨u, hu, t, hut, hts⟩

/-! ## Introduction by a constraint -/

variable {R : Type}

theorem expand_restricting (Γ : Set M) (I : M → Set R) : Restricting Γ (expand Γ I) Prod.fst := by
  rintro _ ⟨t, h, rfl⟩; exact h.1

/-- The family after the introduced distinction is witnessed to answer `r`. -/
def witnessed (Γ : Set M) (I : M → Set R) (r : R) : Set (M × R) := {p | p ∈ expand Γ I ∧ p.2 = r}

/-- **Witnessing an answer keeps every old field iff every old situation admits that answer.** -/
theorem witnessed_fields_iff {I : M → Set R} {r : R} :
    (∀ (B : Type) (q : M → B), Field (witnessed Γ I r) (q ∘ Prod.fst) = Field Γ q) ↔ ∀ m ∈ Γ, r ∈ I m := by
  rw [← Cascade.Supply.conservative_iff, Cascade.Supply.Conservative]
  constructor
  · intro h m hm
    have : m ∈ Prod.fst '' witnessed Γ I r := by rw [h]; exact hm
    obtain ⟨⟨m', r'⟩, ⟨⟨-, hI⟩, hr⟩, hfst⟩ := this
    simp only at hI hr hfst
    subst hr; subst hfst; exact hI
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨p, ⟨⟨hp, -⟩, -⟩, rfl⟩; exact hp
    · intro m hm; exact ⟨(m, r), ⟨⟨hm, h m hm⟩, rfl⟩, rfl⟩

end Cascade.Family.Expansion
