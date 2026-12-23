import Cascade.Relational
import CascadeMemory.Correspondence.Transfer.CarriedAnswers

/-!
# Concerns across a split and across a lapse

A split leaves open which part takes over a concern about the bearer: each choice of part is a different
correspondence, and settles the concern by that part's answer.  Expiry and re-establishment are visible along a
chain of dated correspondences and not in the correspondence from first to last.

With `CarriedAnswers` this treats persistence, split, merge, ambiguity, lapse and return, and a concern that becomes
inapplicable.  Replacement of the bearer is treated only where the concern is read as a question that the new bearer can
answer.  Supersession of one concern by another, invalidation of a concern as distinct from its having no answer,
the identity and transport of the consequences of a response, and conflict or incomparability between several
concerns are not treated.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.Carried

open Cascade.Answer Organization.Incidence

variable {S S' A : Type}

theorem split_choice {ρ : S → S' → Prop} {s : S} {t t' : S'} {c' : S' → Option A} (h : ρ s t) (h' : ρ s t')
    (hne : c' t ≠ c' t') : Field.Underdetermined (exImg ρ {s}) c' ∧
      ∀ i, ρ s i → Field.Determined (exImg (fun x y => ρ x y ∧ y = i) {s}) c' (c' i) :=
  ⟨⟨t, ⟨s, rfl, h⟩, t', ⟨s, rfl, h'⟩, hne⟩,
    fun i hi => ⟨⟨i, s, rfl, hi, rfl⟩, by rintro _ ⟨_, _, _, rfl⟩; rfl⟩⟩

namespace Examples.Radiator

/-- The radiator is replaced by the next one. -/
def swap : Sit → Sit → Prop := fun s t => t = (s.1 + 1, s.2)

/-- Swapping and swapping back relates first to last exactly as leaving everything in place does, so every concern is
carried alike at the end; in between, the concern with that radiator has lapsed in one history and not in the other. -/
theorem lapse_not_in_composite :
    Relational.comp swap (flip swap) = Relational.comp Eq Eq ∧
    Field.Determined (exImg (Relational.comp swap (flip swap)) Γ) thatOne (some true) ∧
    Field.Determined (exImg swap Γ) thatOne none ∧ Field.Determined (exImg Eq Γ) thatOne (some true) := by
  have hc : Relational.comp swap (flip swap) = Eq := by
    ext ⟨m, a⟩ ⟨n, b⟩; simp [Relational.comp, swap, flip]
  have he : exImg Eq Γ = Γ := by ext t; simp [exImg]
  have hb : Field.Determined (exImg Eq Γ) thatOne (some true) := by rw [he]; exact bearer_before
  refine ⟨?_, hc ▸ hb, ⟨⟨(1, true), _, rfl, rfl⟩, ?_⟩, hb⟩
  · rw [hc]; ext s t; simp [Relational.comp]
  · rintro _ ⟨_, rfl, rfl⟩; rfl

end Examples.Radiator

end Cascade.Correspondence.Transfer.Carried
