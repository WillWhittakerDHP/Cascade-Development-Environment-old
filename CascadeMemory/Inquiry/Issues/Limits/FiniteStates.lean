import CascadeMemory.Inquiry.Issues.Limits.PartitionDecomposition

/-!
# Relations under which every finite state resolves

In `ltRel` the resolving states are the finite ones, and in `Gap` every finite state resolves. Gilmore's
condition holds in the first and fails in the second, and neither is pairwise witnessed.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.Limits.PartitionDecomposition

open _root_.Inquiry.Resolution Issues.MentionSome Issues.PartitionDecomposition

theorem mentionSome_ltRel : mentionSome ltRel = finIssue := by
  ext Γ
  refine ⟨fun ⟨n, hn⟩ => (Set.finite_Iio n).subset hn, fun h => ?_⟩
  obtain ⟨n, hn⟩ := Set.Finite.bddAbove h
  exact ⟨n + 1, fun m hm => Nat.lt_succ_of_le (hn hm)⟩

theorem mem_mentionSome_gap_of_finite {Γ : Set (Fin 3 × ℕ)} (h : Γ.Finite) : Γ ∈ mentionSome Gap := by
  refine gap_finPW Γ h fun x _ y _ => (pair_mem_mentionSome_iff Gap x y).2 ⟨.inr (x.2 + y.2 + 1), ?_, ?_⟩ <;>
    (simp only [Gap]; omega)

end Cascade.Inquiry.Issues.Limits.PartitionDecomposition
