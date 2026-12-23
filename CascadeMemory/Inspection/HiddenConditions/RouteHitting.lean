import CascadeMemory.Inspection.HiddenConditions.LeastRouteMenus
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# Exact route menus as hitting sets, and routes that can stand in for each other

A menu taken from the full routes never reports a leak falsely, so it is exact on the admitted passing sets as soon as
it detects every admitted leak (`exact_iff_detects`): it has to meet the set of passing routes of each leaking case
(`exact_iff_hitting`).

Two routes that pass only together can stand in for each other (`correlated_routes_exact`).  So can two labels of one
route, a route being its set of members: all labels but either one of the two give an exact menu, and when that route is
forced there is no least exact menu of labels (`no_least_label_menu`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

theorem exact_iff_detects {P : Type*} {full adm seen : Set (Set P)} :
    Exact full adm seen ↔ seen ⊆ full ∧ ∀ w ∈ adm, leaks full w → leaks seen w :=
  and_congr_right fun h => forall₂_congr fun _ _ => ⟨Iff.mp, fun e => ⟨e, fun ⟨s, hs, hw⟩ => ⟨s, h hs, hw⟩⟩⟩

theorem exact_iff_hitting {P : Type} {full adm seen : Set (Set P)} :
    Exact full adm seen ↔ seen ∈ Sufficiency.PointDetermination.hitting
      {F | F.Nonempty ∧ ∃ w ∈ adm, F = {r | r ∈ full ∧ r ⊆ w}} full := by
  refine exact_iff_detects.trans (and_congr_right fun h => ⟨?_, fun H w hw ⟨r, hr⟩ => ?_⟩)
  · rintro H _ ⟨⟨r, hr⟩, w, hw, rfl⟩
    obtain ⟨s, hs, hsw⟩ := H w hw ⟨r, hr⟩
    exact ⟨s, ⟨h hs, hsw⟩, hs⟩
  · obtain ⟨s, hs, hs'⟩ := H _ ⟨⟨r, hr⟩, w, hw, rfl⟩
    exact ⟨s, hs', hs.2⟩

theorem no_least_label_menu {P I : Type*} {support : I → Set P} {adm : Set (Set P)} {i j : I} (hij : i ≠ j)
    (h : support i = support j) (hi : support i ∈ forced (Set.range support) adm) :
    Exact (Set.range support) adm (support '' {i}ᶜ) ∧ Exact (Set.range support) adm (support '' {j}ᶜ) ∧
      ¬ ∃ T, IsLeast {T | Exact (Set.range support) adm (support '' T)} T := by
  have key : ∀ k l, k ≠ l → support k = support l → Exact (Set.range support) adm (support '' {k}ᶜ) := by
    intro k l hkl e
    have : support '' {k}ᶜ = Set.range support := by
      refine (Set.image_subset_range _ _).antisymm ?_
      rintro _ ⟨m, rfl⟩
      by_cases hm : m = k
      · exact ⟨l, hkl.symm, hm ▸ e.symm⟩
      · exact ⟨m, hm, rfl⟩
    exact this ▸ ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  refine ⟨key i j hij h, key j i hij.symm h.symm, fun ⟨T, hT, hl⟩ => ?_⟩
  obtain ⟨k, hk, e⟩ := mem_every_exact_iff.2 hi _ hT
  by_cases hki : k = i
  · exact hl (key i j hij h) hk hki
  · exact hl (key k i hki e) hk rfl

theorem exists_least_label_menu_iff {P I : Type*} {support : I → Set P} {adm : Set (Set P)} {M : Set (Set P)}
    (hM : IsLeast {T | Exact (Set.range support) adm T} M) :
    (∃ T, IsLeast {T | Exact (Set.range support) adm (support '' T)} T) ↔ Set.InjOn support (support ⁻¹' M) := by
  constructor
  · rintro ⟨T, hT, hl⟩ i hi j hj e
    have hf : ∀ {k}, support k ∈ M → support k ∈ forced (Set.range support) adm := fun hk =>
      mem_every_exact_iff.1 fun _ h => hM.2 h hk
    by_contra hij
    exact (no_least_label_menu hij e (hf hi)).2.2 ⟨T, hT, hl⟩
  · intro h
    have hMr : M ⊆ Set.range support := hM.1.1
    refine ⟨support ⁻¹' M, ?_, fun T hT i hi => ?_⟩
    · rw [Set.mem_setOf_eq, Set.image_preimage_eq_of_subset hMr]
      exact hM.1
    · obtain ⟨j, hj, e⟩ := hM.2 hT hi
      exact h (show support j ∈ M from e ▸ hi) hi e ▸ hj

end Cascade.Inspection.HiddenConditions.RouteCriterion
