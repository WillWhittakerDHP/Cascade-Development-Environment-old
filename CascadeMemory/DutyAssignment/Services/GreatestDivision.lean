import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# The compliant sets of the adequate divisions, and when one contains the others

They are the hull-closed selections that cover the owed circumstances within the requirement.  Given an adequate
division, one has a compliant set containing all the others' iff the hull of all of them together keeps the requirement;
with finitely many parts it is enough that the hull of any two does.  Two that have no common extension
(`Examples.Pumps.exactly_full_not_both_sound`) fail as two sufficient calibrations without a common coarsening do
(`Observation.Calibration.no_common_coarsening`).  Splittings of a criterion over finitely many coordinates are closed
under the operation that a finest one needs (`Form.Splits.Closure.exists_finest`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division Realization

variable {ι J Cir : Type} {X : ι → Type} (u : J → Set ι) (Γ W : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir)
  (Owed : Set Cir)

/-- The sets of histories that comply with some adequate division. -/
def compliantSets : Set (Set (∀ i, X i)) := {S | ∃ D, Adequate u Γ W circ Owed D ∧ Γ ∩ ⋂ j, D j = S}

variable {u Γ W circ Owed}

theorem mem_compliantSets_iff {S : Set (∀ i, X i)} :
    S ∈ compliantSets u Γ W circ Owed ↔ HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨(compliant_selection u hD).2, hD.2.1, hD.2.2⟩
  · exact fun ⟨hS, hW, hC⟩ => ⟨_, realize u hS hW hC⟩

/-- A compliant history discriminates between adequate divisions when it complies with one and not with another.  None
does iff only one hull-closed selection within the requirement covers what is owed.  Which duties were assigned is then
shown only by something other than compliant performance, such as the assignment record. -/
theorem no_discriminating_history_iff :
    ⋃₀ compliantSets u Γ W circ Owed ⊆ ⋂₀ compliantSets u Γ W circ Owed ↔
      {S | HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S}.Subsingleton := by
  rw [show {S | HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S} = compliantSets u Γ W circ Owed from
    Set.ext fun _ => mem_compliantSets_iff.symm]
  exact ⟨fun h S hS T hT => Set.Subset.antisymm (fun x hx => h ⟨S, hS, hx⟩ T hT) fun x hx => h ⟨T, hT, hx⟩ S hS,
    fun h x ⟨S, hS, hx⟩ T hT => h hS hT ▸ hx⟩

theorem exists_greatest_compliant_iff (hne : (compliantSets u Γ W circ Owed).Nonempty) :
    (∃ S, IsGreatest (compliantSets u Γ W circ Owed) S) ↔ Γ ∩ H u (⋃₀ compliantSets u Γ W circ Owed) ⊆ W := by
  constructor
  · rintro ⟨S, hS, hmax⟩ x ⟨hx, hH⟩
    obtain ⟨hc, hW, -⟩ := mem_compliantSets_iff.1 hS
    exact hW (hc.2 ⟨hx, hull_mono u (Set.sUnion_subset hmax) hH⟩)
  · intro h
    have hsub : ⋃₀ compliantSets u Γ W circ Owed ⊆ Γ ∩ H u (⋃₀ compliantSets u Γ W circ Owed) := fun x hx =>
      ⟨let ⟨_, hS, hxS⟩ := hx; (mem_compliantSets_iff.1 hS).1.1 hxS, subset_hull u _ hx⟩
    refine ⟨_, mem_compliantSets_iff.2 ⟨⟨Set.inter_subset_left, fun x hx => ⟨hx.1, ?_⟩⟩, h, ?_⟩, fun S hS =>
      (Set.subset_sUnion_of_mem hS).trans hsub⟩
    · exact hull_least u _ _ (hull_localConj u _) Set.inter_subset_right hx.2
    · obtain ⟨S, hS⟩ := hne
      exact (mem_compliantSets_iff.1 hS).2.2.trans
        (Set.image_mono ((Set.subset_sUnion_of_mem hS).trans hsub))

theorem exists_greatest_compliant_iff_pairwise [Finite J] (hne : (compliantSets u Γ W circ Owed).Nonempty) :
    (∃ S, IsGreatest (compliantSets u Γ W circ Owed) S) ↔
      ∀ S ∈ compliantSets u Γ W circ Owed, ∀ T ∈ compliantSets u Γ W circ Owed, Γ ∩ H u (S ∪ T) ⊆ W := by
  refine ⟨fun ⟨M, hM, hmax⟩ S hS T hT x hx => ?_, fun h => (exists_greatest_compliant_iff hne).2 ?_⟩
  · obtain ⟨hc, hW, -⟩ := mem_compliantSets_iff.1 hM
    exact hW (hc.2 ⟨hx.1, hull_mono u (Set.union_subset (hmax hS) (hmax hT)) hx.2⟩)
  · have hdir : DirectedOn (· ⊆ ·) (compliantSets u Γ W circ Owed) := fun S hS T hT => by
      have hST : S ∪ T ⊆ Γ ∩ H u (S ∪ T) := Set.subset_inter
        (Set.union_subset (mem_compliantSets_iff.1 hS).1.1 (mem_compliantSets_iff.1 hT).1.1) (subset_hull u _)
      exact ⟨_, mem_compliantSets_iff.2 ⟨⟨Set.inter_subset_left, fun x hx =>
          ⟨hx.1, hull_least u _ _ (hull_localConj u _) Set.inter_subset_right hx.2⟩⟩, h S hS T hT,
        (mem_compliantSets_iff.1 hS).2.2.trans (Set.image_mono (Set.subset_union_left.trans hST))⟩,
        Set.subset_union_left.trans hST, Set.subset_union_right.trans hST⟩
    rintro x ⟨hx, hH⟩
    choose d hd hxd using hH
    choose S hS hdS using hd
    have := hne.to_subtype
    obtain ⟨⟨M, hM⟩, hSM⟩ := hdir.directed_val.finite_le fun j => ⟨S j, hS j⟩
    exact (mem_compliantSets_iff.1 hM).2.1 ((mem_compliantSets_iff.1 hM).1.2 ⟨hx, fun j => ⟨d j, hSM j (hdS j), hxd j⟩⟩)

end Cascade.DutyAssignment.Services.Selection
