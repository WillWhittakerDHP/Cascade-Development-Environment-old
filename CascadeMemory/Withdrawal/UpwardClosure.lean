import CascadeMemory.Withdrawal.Core

/-!
# The survival criterion needs upward closure

For a family that is not upward closed, a ground can avoid the withdrawal while membership is lost, even in a
minimal-ground complete stock (`survives_needs_upper`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

theorem survives_needs_upper :
    let U : Set (Set Bool) := {{true}}
    MinComplete U Set.univ ∧ {true} ∈ Grounds U Set.univ ∧ Disjoint {true} (∅ : Set Bool) ∧
      Set.univ \ ∅ ∉ U := by
  have hg : IsGround ({{true}} : Set (Set Bool)) {true} := ⟨rfl, fun _ hT h => hT.ne h⟩
  refine ⟨fun T _ hT => ⟨T, subset_rfl, hT ▸ hg⟩, ⟨Set.subset_univ _, hg⟩, Set.disjoint_empty _, fun h => ?_⟩
  have : false ∈ ({true} : Set Bool) := Set.mem_singleton_iff.1 h ▸ by simp
  simp at this

end Cascade.Withdrawal
