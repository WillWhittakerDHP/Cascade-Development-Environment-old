import Cascade.Reorganization

/-!
# A blob whose parts all carry one component label

After a merge of all the labels of a blob, the present clause makes every component question about the blob false, since
`Fml.inComponent` and `Org.compMember` require a partitioned blob.  The other reading, membership in the sole component, is
constituency of the blob.  Which of the two a one-component blob should have is a choice, not a missing proof.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

variable {n : ℕ} (H : FinHigraph n) {x : Fin n} {k : ℕ} (hk : ∀ y ∈ H.sub x, H.comp x y = k)
include hk

theorem partitioned_false_of_merged : H.partitioned x = false := by
  have hs : H.labels x ⊆ [k] := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
    simp [hk y hy]
  have := ((List.nodup_dedup _).subperm hs).length_le
  simp only [partitioned, decide_eq_false_iff_not, not_le]
  exact Nat.lt_succ_of_le this

theorem component_iff_constituent_of_merged {D : Type} (μ : Fin n → List D) (h0 : H.sub x ≠ []) (b : D) :
    (∃ y ∈ H.component x k, ConstituentOf H μ y b) ↔ ConstituentOf H μ x b := by
  constructor
  · rintro ⟨y, hy, a, ha, h⟩
    exact ⟨a, .head (H.mem_sub_of_mem_component hy) ha, h⟩
  · rintro ⟨a, ha, h⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, ha⟩
    · exact absurd h.1 h0
    · exact ⟨y, (H.mem_component_iff ..).2 ⟨hy, hk y hy⟩, a, ha, h⟩

end Cascade.Reorganization.Refinement
