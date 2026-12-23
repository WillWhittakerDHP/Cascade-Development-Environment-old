import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# What compliant histories show about which division was assigned

A compliant history tells the assigned division from its rivals only if it lies outside their compliant sets, and then
only as far as that set: divisions with the same compliant histories are not told apart.  Among the adequate divisions
of the two pumps' service, the two histories in which the only ready pump delivers lie in every compliant set.  On the
full windows, where exactly one pump must deliver, a compliant history with both ready fixes the set; where at least
one must, no history but those two lies in every set.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection.Examples.TwoPumps

/-- A division adequate for `Exactly` is adequate for `AtLeast` (`adequate_mono`), so the statement covers both. -/
theorem solo_compliant {u : Pump → Set Coord} {D : Pump → Set Hist} (hD : Adequate u Γ AtLeast circ Owed D) :
    {mk true false true false, mk false true false true} ⊆ Γ ∩ ⋂ j, D j := by
  rintro _ (rfl | rfl)
  · obtain ⟨x, hx, hc⟩ := hD.2.2 (true, false) (by simp [Owed])
    have hW := hD.2.1 hx
    have hΓ := hx.1
    convert hx
    revert hΓ hW hc; clear hx; hist_cases x <;> simp [Γ, AtLeast, circ]
  · obtain ⟨x, hx, hc⟩ := hD.2.2 (false, true) (by simp [Owed])
    exact pin_al_01 x hx.1 (hD.2.1 hx) hc ▸ hx

/-- With exactly one to deliver, the compliant histories are the solo ones and one with both ready, whose deliverer
has the priority. -/
theorem exactly_full_compliant {D : Pump → Set Hist} (hD : Adequate full Γ Exactly circ Owed D) :
    Γ ∩ ⋂ j, D j = {mk true false true false, mk false true false true, mk true true true false} ∨
      Γ ∩ ⋂ j, D j = {mk true false true false, mk false true false true, mk true true false true} := by
  have hs := solo_compliant (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast hD)
  have hAB : ¬ (mk true true true false ∈ Γ ∩ ⋂ j, D j ∧ mk true true false true ∈ Γ ∩ ⋂ j, D j) := fun h =>
    Pumps.exactly_full_not_both_sound ⟨D, hD.1, hD.2.1, ⟨_, h.1, rfl, rfl, rfl⟩, _, h.2, rfl, rfl, rfl⟩
  have hsub : ∀ x ∈ Γ ∩ ⋂ j, D j, x = mk true false true false ∨ x = mk false true false true ∨
      x = mk true true true false ∨ x = mk true true false true := fun x hx => by
    have hW := hD.2.1 hx
    have hΓ := hx.1
    revert hΓ hW; clear hx; hist_cases x <;> simp [Γ, Exactly]
  obtain ⟨x, hx, hc⟩ := hD.2.2 (true, true) (by simp [Owed])
  have h10 := hs (Or.inl rfl)
  have h01 := hs (Or.inr rfl)
  rcases hsub x hx with rfl | rfl | rfl | rfl
  · simp [circ] at hc
  · simp [circ] at hc
  · refine Or.inl (Set.Subset.antisymm (fun y hy => ?_) ?_)
    · rcases hsub y hy with h | h | h | rfl
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (hAB ⟨hx, hy⟩).elim]
    · rintro _ (rfl | rfl | rfl) <;> assumption
  · refine Or.inr (Set.Subset.antisymm (fun y hy => ?_) ?_)
    · rcases hsub y hy with h | h | rfl | h
      exacts [Or.inl h, Or.inr (Or.inl h), (hAB ⟨hy, hx⟩).elim, Or.inr (Or.inr h)]
    · rintro _ (rfl | rfl | rfl) <;> assumption

/-- With at least one to deliver, only the solo histories comply with every adequate division.  So complying with all
of them covers no night with both ready, although complying with both `laxA` and `laxB` does (`laxA_inter_laxB`). -/
theorem atLeast_full_shared (x : Hist) :
    (∀ D, Adequate full Γ AtLeast circ Owed D → x ∈ Γ ∩ ⋂ j, D j) ↔
      x = mk true false true false ∨ x = mk false true false true := by
  refine ⟨fun h => ?_, fun h D hD => solo_compliant hD h⟩
  have hA := h _ (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast adequate_primaryA_full)
  have hB := h _ (adequate_mono full (fun _ => subset_rfl) exactly_subset_atLeast adequate_primaryB_full)
  have h1 := Set.mem_iInter.1 hA.2 .A
  have h2 := Set.mem_iInter.1 hA.2 .B
  have h3 := Set.mem_iInter.1 hB.2 .A
  have hΓ := hA.1
  clear hA hB h
  revert h1 h2 h3 hΓ; hist_cases x <;> simp [Γ, primaryA, primaryB]

end Cascade.DutyAssignment.Services.Selection.Examples.TwoPumps
