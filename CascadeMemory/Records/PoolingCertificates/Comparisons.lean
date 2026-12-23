import CascadeMemory.Records.PoolingCertificates.Certificates
import CascadeMemory.Records.PoolingCertificates.Limits

/-!
# Order 1 in the exactly-one background

In the four-bay exactly-one background, order-1 agreement already forces equality of subfamilies, so every claim, in
particular naming the survivor by the mark plan, is order-1 locally refutable there.  The menu bound
`k * m + 1 = 5` is only an upper bound, far from the order needed.
-/

/-! ## The exactly-one background: order 1 is already complete -/

namespace Cascade.Records.PoolingCertificates.Comparisons.MarkOrder
open Cascade.Records.PoolingCertificates

open Mark

theorem locallyRefutable_one (C : Case (Fin 4) Bool → Prop) :
    LocallyRefutable 1 ExactlyOne C := by
  intro x hx hC
  obtain ⟨j, rfl⟩ := exactlyOne_eq hx
  refine ⟨{j}, by simp, fun y hy hCy ha => hC ?_⟩
  obtain ⟨j', rfl⟩ := exactlyOne_eq hy
  have h := ha j (by simp)
  have : j' = j := by simpa [e, eq_comm] using h
  subst this
  exact hCy

/-- Naming the survivor by the mark plan: preserved by order-1 agreement among
exactly-one subfamilies (the menu bound gives only order 5). -/
theorem mark_wins_order1 {F G : Family (Fin 4) Bool} (hF : F ≤ ExactlyOne)
    (hG : G ≤ ExactlyOne) (h : Same 1 F G) :
    MWins ev plan F ↔ MWins ev plan G :=
  (invariant_certain_iff 1 ExactlyOne _).mpr (locallyRefutable_one _) F G hF hG h

/-- The menu bound for the mark, as cited: order `2 * 2 + 1`. -/
theorem mark_menu_bound {F G : Family (Fin 4) Bool} (h : Same (2 * 2 + 1) F G) :
    MWins ev plan F ↔ MWins ev plan G :=
  menu_wins_iff (B := fun _ => True) supp_supported supp_card (fun _ _ => trivial)
    (fun _ _ => trivial) h plan

end Cascade.Records.PoolingCertificates.Comparisons.MarkOrder

/-! ## Necessity of the background restriction:
order-1 agreement among arbitrary families does not preserve `MWins plan`
(the two families leave the exactly-one background). -/

namespace Cascade.Records.PoolingCertificates.Comparisons.BackgroundFamilies
open Cascade.Records.PoolingCertificates

open Mark

/-- All-false case. -/
def z : Case (Fin 4) Bool := fun _ => false

/-- F = {e 0, e 1}; G = F ∪ {all-false}. Same order-1 record; G leaves the background. -/
def F : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1
def G : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1 ∨ x = z

theorem same1 : Same 1 F BackgroundFamilies.G := by
  constructor
  · intro x hx s _
    exact ⟨x, by rcases hx with h | h <;> simp [BackgroundFamilies.G, h], fun _ _ => rfl⟩
  · intro x hx s hs
    rcases hx with h | h | h
    · exact ⟨x, Or.inl h, fun _ _ => rfl⟩
    · exact ⟨x, Or.inr h, fun _ _ => rfl⟩
    · subst h
      have hs1 := Finset.card_le_one.mp hs
      by_cases h0 : (0 : Fin 4) ∈ s
      · refine ⟨e 1, Or.inr rfl, fun i hi => ?_⟩
        have : i = 0 := hs1 i hi 0 h0
        subst this; decide
      · refine ⟨e 0, Or.inl rfl, fun i hi => ?_⟩
        have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
        simp [z, e, hi0]

theorem F_wins : MWins ev plan F := by
  intro x hx
  rcases hx with rfl | rfl <;> decide

theorem G_not_wins : ¬ MWins ev plan BackgroundFamilies.G := by
  intro h
  have := h z (Or.inr (Or.inr rfl))
  revert this; decide

end Cascade.Records.PoolingCertificates.Comparisons.BackgroundFamilies
