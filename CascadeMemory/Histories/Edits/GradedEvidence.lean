import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# When an edit of graded evidence changes nothing

With all-or-nothing evidence, editing an entry leaves the family unchanged iff its old and new conditions agree on the
cases left by the other entries (`ExactConditions.edit_unchanged_iff`).  With graded evidence each standing entry
weights every case by a likelihood instead of admitting or excluding it.  Editing some entries then leaves the
normalized weights unchanged iff their new joint likelihood is a constant multiple of the old one, `l' = c * l`, on the
cases that the other entries give weight, provided some case keeps weight after the edit.  A withdrawal is the case
where the new likelihood is constantly `1`, so it changes nothing iff their joint likelihood is constant and nonzero
there.

Only the condition of an entry is graded here.  Occurrences are as before, so an answer judged by the evidence at its
time is still not reached by later edits, and entries stand or fall with their justifications, so the edited factors
are those of the entries whose content, law or standing changes.  A follow-up about a recorded reply keeps its referent,
which the occurrence fixes; a referent that is itself graded, or read again from the revised weights, is not treated.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Finset

/-- `w` is the weight that the prior and the unedited entries give, `l` and `l'` the joint likelihoods of the edited
entries before and after.  The new weights are not all zero. -/
theorem graded_edit_unchanged_iff {M : Type*} (Γ : Finset M) (w l l' : M → ℝ)
    (h' : ∑ x ∈ Γ, w x * l' x ≠ 0) :
    (∀ m ∈ Γ, w m * l' m / ∑ x ∈ Γ, w x * l' x = w m * l m / ∑ x ∈ Γ, w x * l x) ↔
      ∃ c, ∀ m ∈ Γ, w m ≠ 0 → l' m = c * l m := by
  constructor
  · refine fun H => ⟨(∑ x ∈ Γ, w x * l' x) / ∑ x ∈ Γ, w x * l x, fun m hm hw => mul_left_cancel₀ hw ?_⟩
    have := H m hm
    rw [div_eq_iff h'] at this
    rw [this]; ring
  · rintro ⟨c, hc⟩ m hm
    have e : ∀ m ∈ Γ, w m * l' m = c * (w m * l m) := fun m hm => by
      by_cases hw : w m = 0
      · simp [hw]
      · rw [hc m hm hw]; ring
    rw [sum_congr rfl e, ← mul_sum] at h' ⊢
    rw [e m hm, mul_div_mul_left _ _ (left_ne_zero_of_mul h')]

end Cascade.Histories.Edits
