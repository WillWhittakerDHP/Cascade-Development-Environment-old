import Cascade.Answer.Readings
import Cascade.Family
import Mathlib.Logic.Equiv.Bool

/-!
# Meanings available at some members only, and their identity across members

A rule that selects one meaning at every member exists exactly when each member has one, that is, when expanding the
members by their meanings loses none (`exists_relative_iff_expand`).  Where some member has no meaning there are two
encodings: the expansion drops that member (`Cascade.Family.fst_image_expand`), and an interpreted question keeps it
with the answer *uninterpreted* (`Cascade.Reference.Presentations.DependentCarrier.uninterpreted_mem_iff`).  Dropping
the member treats the use of the name as evidence that it has a meaning; whether to accept that evidence is an input.

Renaming the meanings separately at each member keeps the possible and the forced answers, hence completion-relative
invariance.  It can change family-fixed invariance.  So a reading space whose members may be read differently gives
no ground for calling a meaning at one member the same as a meaning at another; that identification is an input,
and family-fixed readings are where it matters.
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Space

variable {X Sig A : Type}

theorem exists_relative_iff_expand [Nonempty Sig] (S : Space X Sig A) :
    (∃ M, S.Relative M) ↔
      Prod.fst '' Family.expand {x | S.base x} (fun x => {σ | S.within x σ}) = {x | S.base x} := by
  rw [Family.fst_image_expand]
  constructor
  · rintro ⟨M, h⟩
    exact Set.ext fun x => ⟨And.left, fun hx => ⟨hx, M x, h x hx⟩⟩
  · intro h
    have (x : X) : ∃ σ, S.base x → S.within x σ := by
      by_cases hx : S.base x
      · obtain ⟨σ, hσ⟩ := (h.ge hx).2
        exact ⟨σ, fun _ => hσ⟩
      · exact ⟨Classical.arbitrary Sig, fun h => absurd h hx⟩
    exact Classical.skolem.1 this

/-- The space with the meanings at each member `x` renamed by `φ x`. -/
def renameAt (S : Space X Sig A) (φ : X → Sig ≃ Sig) : Space X Sig A where
  base := S.base
  within x σ := S.within x (φ x σ)
  cons x σ := S.cons x (φ x σ)
  ans x σ := S.ans x (φ x σ)

theorem possible_renameAt (S : Space X Sig A) (φ : X → Sig ≃ Sig) (a : A) :
    (S.renameAt φ).Possible a ↔ S.Possible a :=
  exists_congr fun x => and_congr_right fun _ => (φ x).exists_congr_left.trans (by simp [renameAt])

theorem forced_renameAt (S : Space X Sig A) (φ : X → Sig ≃ Sig) (a : A) :
    (S.renameAt φ).Forced a ↔ S.Forced a :=
  exists_congr fun x => and_congr_right fun _ => (φ x).forall_congr_left.trans (by simp [renameAt])

theorem invariant_renameAt (S : Space X Sig A) (φ : X → Sig ≃ Sig) :
    (S.renameAt φ).Invariant ↔ S.Invariant := by
  simp only [invariant_iff, possible_renameAt, forced_renameAt]

theorem fixedInvariant_not_renameAt :
    ∃ φ : Bool → Bool ≃ Bool, exDiffer.FixedInvariant ∧ ¬ (exDiffer.renameAt φ).FixedInvariant := by
  refine ⟨fun x => if x then Equiv.refl _ else Equiv.boolNot, fixedInvariant_not_invariant.1, fun h => ?_⟩
  have := h true false (fun _ _ => trivial) (fun _ _ => trivial)
  simp [Set.ext_iff, field_mem_iff, renameAt, exDiffer] at this

end Cascade.Answer.Readings.Space
