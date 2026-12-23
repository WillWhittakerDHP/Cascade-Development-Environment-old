import CascadeMemory.Histories.JointReturns.CommonHistory
import CascadeMemory.Inquiry.Issues.MentionSome

/-!
# The cycle of three records is an obstruction of a mention-some issue

Take the three observers of `CommonHistory.Examples.ThreeRecords` for situations and words for responses, a word
being acceptable to an observer who would have made their record from it.  Every group of the records but the
whole has a common history, so the issue is that of the triangle `Tri`.  The order of the words matters only to
which words are acceptable; the issue forgets it.

The cycle fails in order alone: one word has the content of all three records (`content_agrees`).  In the triangle of
cases, `Reference.Identity.ProfileRival.triangle_pairwise_not_joint`, there is no order to forget.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory.Examples.ThreeRecords

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome

theorem isObstruction_univ :
    IsObstruction (mentionSome fun i w => proj (Watches i) w = record i) Set.univ := by
  refine ⟨agree_no_common.2.2, fun T hT => ?_⟩
  obtain ⟨z, -, hz⟩ := Set.exists_of_ssubset hT
  have key : ∀ z, ∃ x y : Fin 3, ∀ i, i ≠ z → i = x ∨ i = y := by decide
  obtain ⟨x, y, h⟩ := key z
  exact ((hasCommonHistory_pair_iff agree_no_common.1 x y).2 (agree_no_common.2.1 x y)).mono
    fun i hi => h i fun e => hz (e ▸ hi)

theorem mentionSome_eq_Tri :
    mentionSome (fun i w => proj (Watches i) w = record i) = mentionSome Tri := by
  ext S
  rcases eq_or_ne S Set.univ with rfl | h
  · exact iff_of_false isObstruction_univ.1 Tri_univ_not_mem
  · have h := Set.ssubset_univ_iff.2 h
    exact iff_of_true (isObstruction_univ.2 S h) (Tri_univ_obstruction.1.2 S h)

theorem content_agrees : ∀ i, (proj (Watches i) [0, 1, 2]).Perm (record i) := by decide

end Cascade.Histories.JointReturns.CommonHistory.Examples.ThreeRecords
