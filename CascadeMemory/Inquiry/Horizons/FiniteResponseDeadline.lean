import CascadeMemory.ChoiceSystem.Predecessor.DirectedUnions
import CascadeMemory.ChoiceSystem.Viability.Robust
import CascadeMemory.Inquiry.Horizons.AnswerFields

/-!
# A uniform deadline from one finite response set among many

A guaranteed conclusion has a uniform deadline as soon as every enabled input can be replaced by an
enabled one with finitely many responses, all among its own (`mu_eq_iUnion_stage_of_finite_refinement`).
If every input has finitely many responses it replaces itself: this is
`mu_eq_iUnion_stage_of_finite_responses`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.AnswerFields

open ChoiceSystem.Predecessor (P mem_P_sUnion_iff_finite_response)
open ChoiceSystem.Viability

variable {S X : Type} (T : FormedPresents.Sys S X)

theorem preCtl_eq_P (W : Set S) : preCtl T W = P (rviabChoice { T with adm := Set.univ }) W :=
  Set.ext fun _ => (and_iff_right trivial).symm

theorem mu_eq_iUnion_stage_of_finite_refinement (G : Set S)
    (h : ∀ s x, (∃ t, T.step s x t) → ∃ y, (∃ t, T.step s y t) ∧ {t | T.step s y t}.Finite ∧
      ∀ t, T.step s y t → T.step s x t) : mu T G = ⋃ n, stage T G n := by
  refine Set.Subset.antisymm (mu_least T G ?_) (iUnion_stage_sub_mu T G)
  rintro s (hs | hs)
  · exact Set.mem_iUnion.2 ⟨0, hs⟩
  · rw [preCtl_eq_P, ← Set.sUnion_range, (mem_P_sUnion_iff_finite_response
      (rviabChoice { T with adm := Set.univ }) (s := s) trivial).2 (h s) _
      (Set.range_nonempty _) (stage_mono T G).directed_le.directedOn_range] at hs
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hs
    exact Set.mem_iUnion.2 ⟨n + 1, .inr (preCtl_eq_P T _ ▸ hn)⟩

end Cascade.Inquiry.Horizons.AnswerFields
