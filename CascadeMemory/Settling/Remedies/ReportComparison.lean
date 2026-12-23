import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Obstructions.DecisionComplexity
import CascadeMemory.Settling.Remedies.CoarsestReport

/-!
# Comparing reports

Remedies for the same cases compare by the class of circumstances (demand, tests, access, allowance) in which they let the
inquiry finish: one is at least as good as another over a class if it suffices at every circumstance of the class at which
the other does.  The order depends on the class.  Over a class of circumstances with a response available that includes the
question "which fibre?" with no readings, it is refinement of reports (`reportSuffices_of_refines`,
`refines_of_reportSuffices_fibreQuestion`).  Over the
circumstances of one demand it can be larger: with parity demanded, the report of the parity is strictly better than the
report of one bit when access and allowance vary, and neither refines the other (`Parity.better_not_refines`).

Nor does cost pick out a least report.  A sufficient report with fewer outcomes than every sufficient report of another
partition can be incomparable with a sufficient report (`cheapest_not_coarsest`).  With no readings, the fewest outcomes of
a sufficient report on all the cases is the least number of responses that between them serve every case
(`exists_reportSuffices_zero_iff`), which is set cover.  Set cover is known to be NP-complete, and a report with settling
strategies for its fibres is a certificate of polynomial size (`Obstructions.exists_settles_encard_nodes_le`), so from
explicit tables the problem of the fewest outcomes is NP-complete.  So, by the same certificate, is the least total price
of a choice among given priced reports, which with no further readings is a least-price hitting set
(`Choice.Transversal.sufficient_iff_hits`).  Only the equivalences are proved in Lean, not the complexity.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {X Y ι O : Type}

theorem Parity.better_not_refines :
    let R := Examples.TwoSwitchParity.R
    let t := Examples.TwoSwitchParity.t
    let parity := fun c : Bool × Bool => xor c.1 c.2
    (∀ A n, ReportSuffices R t A n Set.univ parity) ∧ ¬ ReportSuffices R t {false} 1 Set.univ (t false) ∧
      (∃ c c', t false c = t false c' ∧ parity c ≠ parity c') ∧ ∃ c c', parity c = parity c' ∧ t false c ≠ t false c' :=
  ⟨fun _ n b => settleable_mono _ _ subset_rfl n.zero_le subset_rfl
      ⟨.stop b, trivial, fun _ hx => hx.2.symm⟩,
    Examples.TwoSwitchParity.reportX_fails_without_y 1, by decide, by decide⟩

/- Any two cases can be told apart by one reading, and no three can. -/
theorem Parity.settleable_one_iff (S : Set (Bool × Bool)) :
    Settleable Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t Set.univ 1 S ↔ S.ncard ≤ 2 := by
  classical
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  have : ∀ S : Finset (Bool × Bool), ((∃ y, ∀ x ∈ S, y = xor x.1 x.2) ∨ ∃ i : Bool, ∀ o : Bool, ∃ y, ∀ x ∈ S,
      (if i then x.2 else x.1) = o → y = xor x.1 x.2) ↔ S.card ≤ 2 := by decide
  rw [Set.ncard_coe_finset, ← this, Settling.settleable_succ_iff]
  simp only [settleable_zero_iff, mem_mentionSome_iff]
  simp [cell, Examples.TwoSwitchParity.R, Examples.TwoSwitchParity.t]

theorem Parity.maxSettleable_iff (S : Set (Bool × Bool)) :
    MaxSettleable Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t Set.univ 1 Set.univ S ↔ S.ncard = 2 := by
  simp only [MaxSettleable, Set.subset_univ, true_and, settleable_one_iff]
  refine ⟨fun h => h.1.antisymm ?_, fun h => ⟨h.le, fun T hT hST => (Set.eq_of_subset_of_ncard_le hST (h ▸ hT)).ge⟩⟩
  by_contra! hlt
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! hx
    simp [Set.eq_univ_of_forall hx, Set.ncard_univ] at hlt
  exact hx (h.2 (show (insert x S).ncard ≤ 2 from (Set.ncard_insert_le x S).trans hlt) (Set.subset_insert x S)
    (Set.mem_insert x S))

/- Response `y` serves the cases `y` and `y + 1`, and there are no tests. -/
theorem cheapest_not_coarsest :
    let R := fun (x : Fin 4) (y : Fin 3) => x = y.castSucc ∨ x = y.succ
    let t := fun (i : Empty) (_ : Fin 4) => i
    let f : Fin 4 → Bool := fun x => decide (2 ≤ x)
    let g : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    ReportSuffices R t ∅ 0 Set.univ f ∧ ReportSuffices R t ∅ 0 Set.univ g ∧
      (∀ (β : Type) (h : Fin 4 → β), ReportSuffices R t ∅ 0 Set.univ h → (Set.range h).ncard ≤ 2 →
        ∀ x x', h x = h x' ↔ f x = f x') ∧
      (∃ x x', f x = f x' ∧ g x ≠ g x') ∧ ∃ x x', g x = g x' ∧ f x ≠ f x' := by
  intro R t f g
  simp only [ReportSuffices, settleable_zero_iff, mem_mentionSome_iff, fibre, Set.mem_setOf_eq, Set.mem_univ, true_and]
  refine ⟨by decide, by decide, fun β h hs hc => ?_, by decide, by decide⟩
  have ne (a b : Fin 4) (hab : ¬ ∃ y, R a y ∧ R b y) : h a ≠ h b := fun e =>
    hab ((hs (h b)).imp fun y hy => ⟨hy a e, hy b rfl⟩)
  have h02 := ne 0 2 (by decide)
  have h03 := ne 0 3 (by decide)
  have h13 := ne 1 3 (by decide)
  have two (a b c : Fin 4) (hab : h a ≠ h b) (hac : h a ≠ h c) : h b = h c := by
    by_contra hbc
    have : ({h a, h b, h c} : Set β).ncard = 3 := Set.ncard_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩
    have := Set.ncard_le_ncard (s := {h a, h b, h c}) (t := Set.range h) (by rintro _ (rfl | rfl | rfl) <;> simp)
    omega
  have h23 := two 0 2 3 h02 h03
  have h01 := two 3 0 1 h03.symm h13.symm
  intro x x'
  fin_cases x <;> fin_cases x' <;> simp_all [f, eq_comm]

theorem exists_reportSuffices_zero_iff {κ : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} :
    (∃ f : X → κ, ReportSuffices R t A 0 Set.univ f) ↔ ∃ y : κ → Y, ∀ x, ∃ j, R x (y j) := by
  simp only [ReportSuffices, settleable_zero_iff, mem_mentionSome_iff]
  refine ⟨fun ⟨f, h⟩ => ?_, fun ⟨y, h⟩ => ?_⟩
  · choose y hy using h
    exact ⟨y, fun x => ⟨f x, hy _ x ⟨trivial, rfl⟩⟩⟩
  · choose f hf using h
    exact ⟨f, fun j => ⟨y j, fun x hx => hx.2 ▸ hf x⟩⟩

end Cascade.Settling.Remedies
