import CascadeMemory.Observation.Calibration.Sufficiency
import CascadeMemory.Observation.Calibration.CarryOver

/-!
# Boundaries of the calibration and carry-over results

1. Totality: `Sufficient` and `Refines` accept calibrations that produce no outcome in some mode.
   The empty calibration is sufficient for the three-mode problem (`empty_sufficient_wins3`) and refines every
   calibration (`empty_refines`), and the canonical calibration is sufficient even when no strategy wins anywhere
   (`canonical_sufficient_of_unwinnable`).  A sufficient calibration with an outcome in every mode exists iff some
   strategy wins in each mode (`exists_total_sufficient_iff`).
2. Universe: the converse of `refines_iff_forall_sufficient` needs only strategy types in the
   universe of the modes (sections of `R'` as strategies), not in the universe of `O'`.
3. Shape: in `ℤ` a *common* shift of values and errors can change readings;
   the shift that preserves them is value `+c`, error `-c` (`Shift.shift_preserves`). In `Bool` the two coincide.
4. Mutual: the witness `shared_reference_error` compares only corrected readings; the raw readings
   of its two histories differ. With the errors flipped too, the raw readings are equal (`shared_reference_error_raw`).
5. With the error known to be zero, the reading determines the subject with no reference (`known_accuracy_settles`).
   With `a ^^ b = true` known, the estimate `r ^^ u ^^ v ^^ true` is correct (`known_difference_estimate`).
-/

namespace Cascade.Observation.Calibration.Limits

open Calibration

/-! ## 1. Totality -/

theorem empty_sufficient_wins3 :
    Sufficient wins3 (fun (_ : Fin 3) (_ : Empty) => False) :=
  ⟨fun e => e.elim, fun _ _ h => h.elim⟩

theorem empty_refines {M O' : Type*} (R' : M → O' → Prop) :
    Refines (fun (_ : M) (_ : Empty) => False) R' :=
  ⟨fun e => e.elim, fun _ _ h => h.elim⟩

theorem canonical_sufficient_of_unwinnable :
    Sufficient (fun (_ : Unit) (_ : Unit) => False) (flip (fun (_ : Unit) (_ : Unit) => False)) :=
  canonical_sufficient _

theorem exists_total_sufficient_iff.{u, v} {M : Type u} {S : Type v} (wins : S → M → Prop) :
    (∃ (O : Type v) (R : M → O → Prop), (∀ m, ∃ o, R m o) ∧ Sufficient wins R) ↔
      ∀ m, ∃ π, wins π m := by
  constructor
  · rintro ⟨O, R, ht, σ, hσ⟩ m
    obtain ⟨o, ho⟩ := ht m
    exact ⟨σ o, hσ m o ho⟩
  · intro h
    exact ⟨S, flip wins, h, canonical_sufficient wins⟩

/-! ## 2. Universe: strategies in the universe of the modes suffice -/

theorem refines_iff_forall_sufficient_modeUniv.{u, v, w} {M : Type u} {O : Type v} {O' : Type w}
    (R : M → O → Prop) (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S' : Type u) (wn : S' → M → Prop), Sufficient wn R' → Sufficient wn R := by
  constructor
  · intro h S' wn h'; exact sufficient_of_refines wn h h'
  · intro h
    -- strategies: the sections of `R'`, as subsets of `M`
    let S' : Type u := {A : Set M // ∃ o', A = {m | R' m o'}}
    obtain ⟨σ, hσ⟩ := h S' (fun A m => m ∈ A.1)
      ⟨fun o' => ⟨{m | R' m o'}, o', rfl⟩, fun _ _ hmo => hmo⟩
    classical
    refine ⟨fun o => Classical.choose (σ o).2, fun m o hmo => ?_⟩
    have hm : m ∈ (σ o).1 := hσ m o hmo
    have e := Classical.choose_spec (σ o).2
    rw [e] at hm
    exact hm

/-! ## 3. Shape: in ℤ a common shift is not transcript-preserving; the opposite shift is -/

theorem common_shift_changes_reading : (0 + 1 : ℤ) + (0 + 1) ≠ 0 + 0 := by decide

theorem bool_common_shift (v e c : Bool) : ((v ^^ c) ^^ (e ^^ c)) = (v ^^ e) := by
  cases v <;> cases e <;> cases c <;> rfl

/-! ## 4. Mutual: raw versus corrected transcripts -/

/-- Raw transcript of two instruments: reference reading and subject reading of each. -/
def rawT (z x a₁ b₁ a₂ b₂ : Bool) : Bool × Bool × Bool × Bool :=
  (z ^^ a₁, x ^^ b₁, z ^^ a₂, x ^^ b₂)

theorem shared_reference_error_raw_differs :
    rawT false false false false false false ≠ rawT true true false false false «false» := by decide

theorem shared_reference_error_raw :
    rawT false false false false false false = rawT true true true true true «true» := by decide

/-! ## 5. A known error, and a known difference of errors -/

theorem known_accuracy_settles (x x' : Bool) (h : (x ^^ false) = (x' ^^ false)) : x = x' := by
  simpa using h

theorem known_difference_estimate (r x a b : Bool) (h : (a ^^ b) = true) :
    (((r ^^ (r ^^ a)) ^^ (x ^^ b)) ^^ true) = x := by
  cases r <;> cases x <;> cases a <;> cases b <;> simp_all

end Cascade.Observation.Calibration.Limits
