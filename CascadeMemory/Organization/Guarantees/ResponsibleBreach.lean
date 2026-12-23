import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Organization.Guarantees.OccasionKinds

/-!
# Which breach mattered

A run can show that some duty was breached without showing which breach mattered, whether it succeeded
(`diagnoses_final10_iff`) or failed. A breach is responsible for a failure if the compliant counterpart succeeds
(`OccasionKind.histories`). An admitted family and its duties do not give the counterpart: it takes, besides, what
counts as the same circumstances, and one compliant history in each. Where each part's behaviour is a coordinate and
its duty is to keep a setting, the counterpart puts every part at its setting.

If the counterpart succeeds, some of the breaches could have mattered (`exists_updatedCause_of_counterpart`), though
perhaps none would have made the difference alone (`DutyAssignment.Contribution.Examples.OverlappingDisjuncts`). The
converse fails: one part's compliance can avert a failure that compliance by all would not (`pump_partial_compliance`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

open Set Causation.Actual.MinimalEdits
open Limits (pumpW4)

/-- `f` is failure, `a` the actual behaviour and `s` the settings, so `diff a s` is the set of parts in breach. The
alternative to each breach is compliance: the parts in `T`, complying together, would have averted the failure, and no
proper part of `T` would. Each of these breaches could have mattered (`UpdatedCause`); if `T` is a single part, its
breach made the difference (`ModifiedCause`). -/
theorem exists_updatedCause_of_counterpart {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] {f : (∀ i, α i) → Prop} {a s : ∀ i, α i} (ha : f a) (hs : ¬ f s) :
    ∃ T ⊆ diff a s, T.Nonempty ∧ MinimalDefeatingEdit f a (patch a s T) ∧ (∀ i ∈ T, UpdatedCause f a i) ∧
      ∀ i, T = {i} → ModifiedCause f a i := by
  obtain ⟨T, hT, h⟩ := exists_minimalDefeatingEdit_sub hs
  refine ⟨T, hT, Finset.nonempty_iff_ne_empty.2 ?_, h, fun i hi => ?_, ?_⟩
  · rintro rfl
    exact h.1 (by rwa [patch_empty])
  · exact (updatedCause_iff_mem_minimalDefeatingEdit f a i).2 ⟨_, h, by rwa [diff_patch hT]⟩
  · rintro i rfl
    refine ⟨ha, s i, ?_⟩
    convert h.1 using 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

/-- Pump at `T = 4`, settings `(11, 9)`: final volume 10 is a success that reveals a breach and locates none. -/
theorem diagnoses_final10_iff (S : Set Station) : Diagnoses pumpDuty (evidence4 10) S ↔ S = univ := by
  refine ⟨fun h => eq_univ_of_forall ?_, ?_⟩
  · rintro (_ | _)
    · obtain ⟨_ | _, hi, hn⟩ := h (9, 9) ⟨by simp [pumpΓ], by simp [final4]⟩
      exacts [hi, (hn rfl).elim]
    · obtain ⟨_ | _, hi, hn⟩ := h (11, 11) ⟨by simp [pumpΓ], by simp [final4]⟩
      exacts [(hn rfl).elim, hi]
  · rintro rfl
    exact (reveals_iff_diagnoses _ _ _ _).1 reveals_final10

/-- Pump at `T = 4`, settings `(11, 9)`, whose compliant counterpart `(11, 9)` fails. At rates `(10, 8)` both parts are
in breach, and the outlet's compliance alone would have averted the failure. At `(11, 8)` only the outlet is, and
though its compliance would not have averted the failure, the rate 10, a breach too, would have. -/
theorem pump_partial_compliance :
    ((11, 9) : ℤ × ℤ) ∉ pumpW4 ∧ ((10, 8) : ℤ × ℤ) ∉ pumpW4 ∧ ((10, 9) : ℤ × ℤ) ∈ pumpW4 ∧
      ((11, 8) : ℤ × ℤ) ∉ pumpW4 ∧ ((11, 10) : ℤ × ℤ) ∈ pumpW4 := by
  simp [pumpW4, final4]

end Cascade.Organization.Guarantees
