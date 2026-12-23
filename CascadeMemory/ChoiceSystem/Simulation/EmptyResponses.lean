import CascadeMemory.ChoiceSystem.Simulation.FreshState

/-!
# Reading an empty response set as staying put

`IsSimStay` reads a choice of `x` with no response as staying at `x`.  With this clause not only the transport of
horizons and viability (`IsSimStay.le_hle`) but also the characterization of `V = L` (`V_eq_L_iff_star_isSimStay`) holds
with no hypothesis on `M`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

theorem V_eq_L_iff_star_isSimStay : V M = L M ↔ IsSimStay (star M) (hle (star M)) := by
  refine ⟨fun h => ⟨(V_eq_L_iff_star_isSim M).1 h, fun x y hxy hx c hc he => ?_⟩,
    fun h => (V_eq_L_iff_star_isSim M).2 h.1⟩
  have hV : V (star M) = L (star M) := by rw [V_star, L_star, h]
  have hxV : x ∈ V (star M) := (P (star M)).map_gfp.le
    ⟨hx, c, hc, he.symm ▸ Set.empty_subset _⟩
  obtain ⟨-, c', hc', hr⟩ := (P (star M)).map_gfp.ge (hV ▸ mem_L_of_hle _ (hV ▸ hxV) hxy : y ∈ V (star M))
  exact ⟨c', hc', fun y' hy' => hle_of_mem_L _ (hV ▸ hr hy')⟩

end Cascade.ChoiceSystem.Simulation
