import CascadeMemory.ChoiceSystem.Simulation.FreshState

/-!
# Reading an empty response set as staying put

`IsSimStay` adds to `IsSim` a clause for a choice of `x` with no response, read as staying at `x`: it is answered
by a choice all of whose responses are related to `x` itself.  With this clause both the transport of horizons
and viability (`IsSimStay.le_hle`) and the characterization of `V = L` (`V_eq_L_iff_star_isSimStay`) hold with no
hypothesis on `M`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- `R` is a simulation and, for `R x y` with `x` admitted, an enabled choice of `x` with no response is
answered by an enabled choice of `y` all of whose responses are related to `x`. -/
def IsSimStay (R : S → S → Prop) : Prop :=
  IsSim M R ∧ ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c → M.resp x c = ∅ →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', R x y'

variable {M} in
theorem IsSimStay.le_hle {R : S → S → Prop} (hR : IsSimStay M R) (ha : AdmPres M R) {x y : S}
    (h : R x y) : hle M x y ∧ (x ∈ V M → y ∈ V M) := by
  constructor
  · intro n
    induction n generalizing x y with
    | zero => exact ha x y h
    | succ n ih =>
      intro hx
      obtain ⟨hxa, c, hc, hr⟩ := id hx
      obtain he | hne := (M.resp x c).eq_empty_or_nonempty
      · obtain ⟨c', hc', h'⟩ := hR.2 x y h hxa c hc he
        exact ⟨ha x y h hxa, c', hc', fun y' hy' => ih (h' y' hy') (iter_succ_sub M n hx)⟩
      · obtain ⟨c', hc', h'⟩ := hR.1 x y h hxa c hc (hr.trans (iter_sub_adm M n)) hne
        exact ⟨ha x y h hxa, c', hc', fun y' hy' => let ⟨_, hx', q⟩ := h' y' hy'; ih q (hr hx')⟩
  · refine fun hx => (P M).le_gfp (a := {y | ∃ x ∈ V M, R x y}) ?_ ⟨x, hx, h⟩
    rintro y ⟨x, hx, h⟩
    obtain ⟨hxa, c, hc, hr⟩ := (P M).map_gfp.ge hx
    obtain he | hne := (M.resp x c).eq_empty_or_nonempty
    · obtain ⟨c', hc', h'⟩ := hR.2 x y h hxa c hc he
      exact ⟨ha x y h hxa, c', hc', fun y' hy' => ⟨x, hx, h' y' hy'⟩⟩
    · obtain ⟨c', hc', h'⟩ := hR.1 x y h hxa c hc (hr.trans (V_sub_adm M)) hne
      exact ⟨ha x y h hxa, c', hc', fun y' hy' => let ⟨x', hx', q⟩ := h' y' hy'; ⟨x', hr hx', q⟩⟩

theorem V_eq_L_iff_star_isSimStay : V M = L M ↔ IsSimStay (star M) (hle (star M)) := by
  refine ⟨fun h => ⟨(V_eq_L_iff_star_isSim M).1 h, fun x y hxy hx c hc he => ?_⟩,
    fun h => (V_eq_L_iff_star_isSim M).2 h.1⟩
  have hV : V (star M) = L (star M) := by rw [V_star, L_star, h]
  have hxV : x ∈ V (star M) := (P (star M)).map_gfp.le
    ⟨hx, c, hc, he.symm ▸ Set.empty_subset _⟩
  obtain ⟨-, c', hc', hr⟩ := (P (star M)).map_gfp.ge (hV ▸ mem_L_of_hle _ (hV ▸ hxV) hxy : y ∈ V (star M))
  exact ⟨c', hc', fun y' hy' => hle_of_mem_L _ (hV ▸ hr hy')⟩

end Cascade.ChoiceSystem.Simulation
