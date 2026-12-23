import CascadeMemory.ChoiceSystem.Simulation.FreshState

/-!
# Reading an empty response set as staying put

`stay M` replaces each empty response set at `s` by `{s}`.  The horizons and the kernel do not change,
and no response set is empty, so for simulations of `stay M` both the transport of horizons and
viability and the characterization of `V = L` hold with no hypothesis on `M`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- `M` with each empty response set at `s` replaced by `{s}`. -/
def stay : ChoiceSys S C := { M with resp := fun s c => {t | t ∈ M.resp s c ∨ M.resp s c = ∅ ∧ t = s} }

theorem noEmptyResp_stay : NoEmptyResp (stay M) := fun s c _ => by
  obtain h | ⟨t, ht⟩ := (M.resp s c).eq_empty_or_nonempty
  exacts [⟨s, .inr ⟨h, rfl⟩⟩, ⟨t, .inl ht⟩]

theorem mem_P_stay {D : Set S} {s : S} (hs : s ∈ D) : s ∈ P (stay M) D ↔ s ∈ P M D :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ ht => h (.inl ht), fun h _ ht => ht.elim (fun ht => h ht) fun ht => ht.2 ▸ hs⟩

theorem iter_stay (n : ℕ) : iter (stay M) n = iter M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext s
    constructor <;> intro h
    · have hs := iter_succ_sub _ n h
      rw [ih] at hs
      have h' : s ∈ P (stay M) (iter (stay M) n) := h
      rw [ih] at h'
      exact (mem_P_stay M hs).1 h'
    · show s ∈ P (stay M) (iter (stay M) n)
      rw [ih]
      exact (mem_P_stay M (iter_succ_sub M n h)).2 h

theorem V_stay : V (stay M) = V M :=
  Set.Subset.antisymm ((P M).le_gfp fun _ hs => (mem_P_stay M hs).1 ((P _).map_gfp.ge hs))
    ((P (stay M)).le_gfp fun _ hs => (mem_P_stay M hs).2 ((P M).map_gfp.ge hs))

theorem hle_stay : hle (stay M) = hle M := by simp only [funext_iff, hle, iter_stay, implies_true]

theorem stay_sim_le_hle {R : S → S → Prop} (hR : IsSim (stay M) R) (ha : AdmPres M R) {x y : S}
    (h : R x y) : hle M x y ∧ (x ∈ V M → y ∈ V M) :=
  ⟨hle_stay M ▸ sim_le_hle _ (noEmptyResp_stay M) hR ha x y h, fun hx =>
    V_stay M ▸ sim_preserves_V _ (noEmptyResp_stay M) hR ha h (V_stay M ▸ hx)⟩

theorem V_eq_L_iff_stay_star_isSim : V M = L M ↔ IsSim (stay (star M)) (hle (star M)) := by
  have hL : L (stay (star M)) = L (star M) := by simp only [L, iter_stay]
  rw [← hle_stay, hle_isSim_iff_dichotomy_of_ne _ (noEmptyResp_stay _), V_stay, hL, V_star, L_star]
  refine ⟨fun h => .inr (h ▸ rfl), fun h => h.elim (fun h => ?_) lift_injective⟩
  have : (none : Option S) ∈ P (stay (star M)) (lift (L M)) :=
    (mem_P_stay _ (none_mem_lift _)).2 (P_adjoin M subset_rfl (L M) ▸ none_mem_lift _)
  exact (h ▸ this : _ ∈ (∅ : Set _)).elim

end Cascade.ChoiceSystem.Simulation
