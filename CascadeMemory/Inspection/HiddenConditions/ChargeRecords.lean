import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# What a successful charge discloses, and which reading of the parts a tested record answers

A successful charge test and an untested record with the sewer observed to be charged leave the same insides, so every
question about the inside has the same answers after either (`charge_act_or_observation`).  They differ only for a
question about the act.  This is about one current inside and says nothing of what the act changed.

After a tested odor, whether a designated part is closed stays open (`tested_odor`), while *every participant is closed*
is settled as false.  After a tested quiet reading both are open (`tested_quiet`), so there the choice of reading is
idle (`every_participant_closed`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.SealAndCheckValve

open Cascade.Answer Cascade.Family

theorem charge_act_or_observation (org : SealAndCheckValve.Org) (o : Bool) {A : Type} (q : Inside → A) :
    Field (restrict (Γ org) (ev true o)) (q ∘ Prod.fst) =
        q '' {x | x.sewer = .charged ∧ gasAtFixture org x = o} ∧
      Field (restrict (Γ org) fun m => ev false o m ∧ m.1.sewer = .charged) (q ∘ Prod.fst) =
        q '' {x | x.sewer = .charged ∧ gasAtFixture org x = o} := by
  constructor <;> ext a <;> constructor
  · rintro ⟨⟨x, t, o'⟩, ⟨hm, rfl, rfl⟩, rfl⟩
    simp only [Γ, lawful, Set.mem_ofPred_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hm
    exact ⟨x, ⟨hm.2, hm.1.symm⟩, rfl⟩
  · rintro ⟨x, ⟨hc, rfl⟩, rfl⟩
    exact ⟨(x, ⟨true, _⟩), ⟨by simp [Γ, lawful, gasAtFixture, hc], rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨x, t, o'⟩, ⟨hm, ⟨rfl, rfl⟩, hc⟩, rfl⟩
    simp only [Γ, lawful, Set.mem_ofPred_eq, Bool.and_eq_true, beq_iff_eq] at hm
    exact ⟨x, ⟨hc, hm.1.symm⟩, rfl⟩
  · rintro ⟨x, ⟨hc, rfl⟩, rfl⟩
    exact ⟨(x, ⟨false, gasAtFixture org x⟩), ⟨by simp [Γ, lawful], ⟨rfl, rfl⟩, hc⟩, rfl⟩

theorem every_participant_closed :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (fun m => orgOut.flatten.all (!passes · m.1)) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false))
        (fun m => orgOut.flatten.all (!passes · m.1)) := by
  refine ⟨⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

end Cascade.Inspection.HiddenConditions.SealAndCheckValve
