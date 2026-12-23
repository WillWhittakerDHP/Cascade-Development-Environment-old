import Cascade.Answer.Readings

/-!
# Fields of the example reading spaces

* Every reading of `exThree` has the field `{yes, no}`, and every relative reading of `exSelf` has the field
  `{true, false}`.
* The reading of `exHidden` by the negated hidden bit empties the family, as the reading of `exDiffer` by the other
  value does (`Cascade.Answer.Readings.exEmpty`).
* Where some stratum member admits no meaning within its contract, no reading is relative, and invariance and forcing
  hold vacuously (`vacuous`).  In `exFixed` no reading is family-fixed, so family-fixed invariance is vacuous there.
* Invariance over the readings uniform through an observation implies family-fixed invariance
  (`UniformInvariance.uniformInvariant_fixedInvariant`).  Whether the converse fails depends on the observation:
  through the identity it does (`exDiffer_strict_id`), and through a constant the two are equivalent
  (`UniformInvariance.uniformInvariant_const_iff`).
* The relative readings share one verdict exactly when the space is invariant (`exists_shared_verdict_iff`).
-/

namespace Cascade.Answer.Readings.Examples.ForcedAndRelativeFields
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

theorem exThree_field (M : Fin 3 → Bool) : exThree.field M = {Ans.yes, Ans.no} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩
    by_cases hx : x = 1
    · subst hx; right; rfl
    · left; simp [exThree, hx]
  · rintro (rfl | rfl)
    · exact ⟨0, trivial, Or.inl (by decide), by simp [exThree]⟩
    · exact ⟨1, trivial, Or.inl (by decide), by simp [exThree]⟩

theorem vacuous {S : Space X Sig A} {x : X} (hb : S.base x) (hn : ∀ σ, ¬ S.within x σ) :
    (∀ M, ¬ S.Relative M) ∧ S.Invariant ∧ ∀ a, S.Forced a :=
  ⟨fun M hM => hn _ (hM x hb), fun M _ hM _ => absurd (hM x hb) (hn _),
   fun _ => ⟨x, hb, fun σ hw => absurd hw (hn σ)⟩⟩

theorem exFixed_fixedInvariant : exFixed.FixedInvariant :=
  fun σ _ h _ => absurd h (fixed_may_not_exist.2 σ)

theorem exHidden_negHidden_empty : exHidden.family (fun x => !x.2) = ∅ := by
  ext x
  simp only [family, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hc⟩
  cases h : x.2 <;> simp [exHidden, h] at hc

theorem exSelf_relative_field (M : Bool → Bool) (hM : exSelf.Relative M) :
    exSelf.field M = {true, false} := by
  ext a
  rw [field_mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, -, rfl⟩; cases x <;> simp [exSelf]
  · rintro (rfl | rfl)
    · exact ⟨true, trivial, hM true trivial, rfl⟩
    · exact ⟨false, trivial, hM false trivial, rfl⟩

theorem exDiffer_strict_id : exDiffer.FixedInvariant ∧ ¬ exDiffer.UniformInvariant id := by
  refine ⟨fixedInvariant_not_invariant.1, fun h => fixedInvariant_not_invariant.2 ?_⟩
  exact fun M M' hM hM' => h M M' hM hM' ⟨M, fun _ => rfl⟩ ⟨M', fun _ => rfl⟩

theorem exists_shared_verdict_iff {S : Space X Sig Ans} :
    (∃ v, ∀ M, S.Relative M → S.verdict M = v) ↔ S.Invariant := by
  constructor
  · rintro ⟨v, h⟩; exact invariant_of_verdicts h
  · intro hi
    by_cases hex : ∃ M, S.Relative M
    · obtain ⟨M0, hM0⟩ := hex
      exact ⟨S.verdict M0, fun M hM => verdict_congr (hi M M0 hM hM0)⟩
    · exact ⟨.noAdmissible, fun M hM => absurd ⟨M, hM⟩ hex⟩

end Cascade.Answer.Readings.Examples.ForcedAndRelativeFields
