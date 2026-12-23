import CascadeMemory.Inspection.HiddenConditions.LeastRouteMenus
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# Exact route menus as hitting sets, and routes that can stand in for each other

A menu taken from the full routes never reports a leak falsely, so it is exact on the admitted passing sets as soon as it
detects every admitted leak (`exact_iff_detects`): it has to meet the set of passing routes of each leaking case
(`exact_iff_hitting`).

Two single-member routes that pass together in every admitted case, and do pass in one, are each exact alone, so there
is no least exact menu (`correlated_routes_exact`).  The same happens to labels, such as repeated sensors: a route is its
set of members, and two labels of one route can replace each other in every exact menu.  When that route is forced there
is no least exact menu of labels (`no_least_label_menu`), even where the least menu of routes exists.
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

theorem correlated_routes_exact {P : Type*} {a b : P} {adm : Set (Set P)} (hab : a ≠ b)
    (h : ∀ w ∈ adm, a ∈ w ↔ b ∈ w) (hp : ∃ w ∈ adm, a ∈ w) :
    Exact {{a}, {b}} adm {{a}} ∧ Exact {{a}, {b}} adm {{b}} ∧
      ¬ ∃ seen, IsLeast {s | Exact {{a}, {b}} adm s} seen := by
  have ha : Exact {{a}, {b}} adm {{a}} := ⟨by simp, fun w hw => by simp [leaks, h w hw]⟩
  have hb : Exact {{a}, {b}} adm {{b}} := ⟨by simp, fun w hw => by simp [leaks, h w hw]⟩
  refine ⟨ha, hb, fun ⟨seen, hs, hl⟩ => ?_⟩
  obtain ⟨w, hw, haw⟩ := hp
  obtain ⟨s, hs', -⟩ := (hs.2 w hw).1 ⟨{a}, by simp, by simpa using haw⟩
  exact hab (Set.singleton_injective ((hl ha hs').symm.trans (hl hb hs')))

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

end Cascade.Inspection.HiddenConditions.RouteCriterion
