import Cascade.Support
import Mathlib.Data.Fintype.Pi

/-!
# What the relation "this report matters to this question" does not say

`Frame.Matters` compares accepting a report with rejecting it.  Deleting a premise compares keeping it with leaving it
out, so a report that repeats an admitted premise can matter although neither copy is essential
(`matters_not_essential`).  Nor does the relation between single reports and questions say which reports matter
together: two reports, neither of which matters, can matter when read as one (`matters_jointly`).  An incidence of
sets of reports with questions therefore holds more than a relation between reports and questions; an incidence of
single reports is that relation.
-/

set_option autoImplicit false

namespace Cascade.Supply
open Cascade.Answer Cascade.Support

theorem matters_not_essential :
    let prem : Bool → Bool → Prop := fun _ m => m = true
    let F : Frame Bool Bool := ⟨fam Set.univ prem {true}, []⟩
    F.Matters prem false id ∧ Excludes Set.univ prem id {false} Set.univ ∧
      ∀ p, ¬ Essential Set.univ prem id {false} Set.univ p := by
  refine ⟨(report_matters_iff _ _ _ _).2 fun h => ?_, fun m hm => ?_, fun p hp => hp.2.2 fun m hm => ?_⟩
  · have ht : true ∈ Field (Frame.accepted ⟨fam Set.univ (fun _ m : Bool => m = true) {true}, []⟩
        (fun _ m : Bool => m = true) false) id := ⟨true, ⟨⟨trivial, fun _ _ => rfl⟩, rfl⟩, rfl⟩
    rw [h] at ht
    obtain ⟨m, hm, -⟩ := ht
    exact hm.2 (hm.1.2 true rfl)
  · simp [show m = true from hm.2 true trivial]
  · simp [show m = true from hm.2 (!p) ⟨trivial, by simp⟩]

/-- Situations are pairs of truth values, report `i` says that coordinate `i` is true, and the question is whether the
two coordinates differ. -/
theorem matters_jointly :
    let F : Frame (Bool → Bool) Bool := ⟨Set.univ, []⟩
    let q : (Bool → Bool) → Bool := fun m => xor (m false) (m true)
    (∀ r, ¬ F.Matters (fun r m => m r = true) r q) ∧ F.Matters (fun _ m => ∀ r, m r = true) true q := by
  simp only [report_matters_iff, ne_eq, not_not, Field, Frame.accepted, Frame.rejected, Family.restrict, Set.ext_iff,
    Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  decide

end Cascade.Supply
