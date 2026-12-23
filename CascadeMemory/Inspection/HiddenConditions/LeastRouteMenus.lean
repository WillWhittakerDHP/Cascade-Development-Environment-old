import CascadeMemory.Inspection.HiddenConditions.RouteCriterion
import CascadeMemory.Choice.Transversal.Basic

/-!
# When a least exact menu of monitored routes exists

A menu taken from the full routes is exact on the admitted passing sets iff it holds a passing route wherever one
passes, since a passing monitored route is always a leak.  A route lies in every exact menu iff somewhere it is the only
one passing.  These routes form the least exact menu if they are exact, and otherwise there is none.  No finiteness is
assumed.  When two routes pass only together and do pass somewhere, either alone is exact and no route is forced, so
there is no least exact menu (`no_least_exact_correlated`).

Exactness is a hitting condition on the routes passing at each leaking case, while a menu of tests, route `r` reading
whether `r` passes, has to separate the pairs of cases with different answers.  An exact menu is sufficient as a menu of
tests (`sufficient_of_exact`), but not conversely: when the two routes `{false}` and `{true}` are admitted only as the
passing sets `{false}` and `{true}`, every admitted case leaks, so no test is needed, yet only both routes together are
exact (`exact_not_sufficient_converse`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

variable {P : Type*} {full adm : Set (Set P)}

/-- `seen` is taken from the full routes and leaks at the same admitted passing sets. -/
def Exact (full adm seen : Set (Set P)) : Prop := seen ⊆ full ∧ ∀ w ∈ adm, leaks full w ↔ leaks seen w

/-- The routes that are the only one passing at some admitted passing set. -/
def forced (full adm : Set (Set P)) : Set (Set P) := {r | ∃ w ∈ adm, {s | s ∈ full ∧ s ⊆ w} = {r}}

theorem mem_every_exact_iff {r : Set P} : (∀ seen, Exact full adm seen → r ∈ seen) ↔ r ∈ forced full adm := by
  constructor
  · intro h
    by_contra hr
    refine (h (full \ {r}) ⟨Set.diff_subset, fun w hw => ⟨?_, fun ⟨s, hs, hsw⟩ => ⟨s, hs.1, hsw⟩⟩⟩).2 rfl
    rintro ⟨s, hs, hsw⟩
    by_contra hn
    have key : ∀ s ∈ full, s ⊆ w → s = r := fun s hs hsw => by_contra fun hne => hn ⟨s, ⟨hs, hne⟩, hsw⟩
    exact hr ⟨w, hw, Set.eq_singleton_iff_unique_mem.2 ⟨key s hs hsw ▸ ⟨hs, hsw⟩, fun s' h' => key s' h'.1 h'.2⟩⟩
  · rintro ⟨w, hw, hr⟩ seen ⟨hsub, h⟩
    have hrw : r ∈ {s | s ∈ full ∧ s ⊆ w} := hr ▸ rfl
    obtain ⟨s, hs, hsw⟩ := (h w hw).1 ⟨r, hrw⟩
    have : s ∈ ({r} : Set (Set P)) := hr ▸ ⟨hsub hs, hsw⟩
    exact this ▸ hs

theorem isLeast_exact_iff {seen : Set (Set P)} :
    IsLeast {s | Exact full adm s} seen ↔ seen = forced full adm ∧ Exact full adm seen := by
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨Set.Subset.antisymm (fun r hr => mem_every_exact_iff.1 fun s hs => hl hs hr)
      fun r hr => mem_every_exact_iff.2 hr _ h, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, fun s hs r hr => mem_every_exact_iff.2 hr s hs⟩

theorem sufficient_of_exact {Q : Type} {full adm seen : Set (Set Q)} (h : Exact full adm seen) :
    Choice.Transversal.Sufficient (_root_.Inquiry.Resolution.partIssue (leaks full)) (fun r w => r ⊆ w) seen adm := by
  rw [Choice.Transversal.sufficient_partIssue_iff]
  have key : ∀ w ∈ adm, ∀ w' ∈ adm, leaks full w → ¬ leaks full w' → ∃ r ∈ seen, (r ⊆ w) ≠ (r ⊆ w') := by
    intro w hw w' hw' hl hl'
    obtain ⟨r, hr, hrw⟩ := ((h.2 w hw).1 hl)
    exact ⟨r, hr, fun e => hl' ((h.2 w' hw').2 ⟨r, hr, e ▸ hrw⟩)⟩
  intro w hw w' hw' hne
  by_cases hl : leaks full w
  · exact key w hw w' hw' hl fun hl' => hne (propext ⟨fun _ => hl', fun _ => hl⟩)
  · have hl' : leaks full w' := by_contra fun hl' => hne (propext ⟨fun h => (hl h).elim, fun h => (hl' h).elim⟩)
    exact (key w' hw' w hw hl' hl).imp fun r ⟨hr, hne⟩ => ⟨hr, Ne.symm hne⟩

theorem exact_not_sufficient_converse :
    let full : Set (Set Bool) := {{false}, {true}}
    Choice.Transversal.Sufficient (_root_.Inquiry.Resolution.partIssue (leaks full)) (fun r w => r ⊆ w) ∅ full ∧
      ∀ seen, Exact full full seen ↔ seen = full := by
  intro full
  have hl : ∀ w ∈ full, leaks full w := fun w hw => ⟨w, hw, subset_rfl⟩
  refine ⟨(Choice.Transversal.sufficient_partIssue_iff _).2 fun w hw w' hw' hne =>
    (hne (propext ⟨fun _ => hl w' hw', fun _ => hl w hw⟩)).elim, fun seen => ⟨fun h => ?_, ?_⟩⟩
  · refine h.1.antisymm fun r hr => ?_
    obtain ⟨s, hs, hsr⟩ := (h.2 r hr).1 (hl r hr)
    have : s = r := by
      rcases h.1 hs with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all
    exact this ▸ hs
  · rintro rfl
    exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem no_least_exact_correlated :
    let full : Set (Set Bool) := {{false}, {true}}
    let adm : Set (Set Bool) := {w | false ∈ w ↔ true ∈ w}
    ¬ ∃ seen, IsLeast {s | Exact full adm s} seen := by
  intro full adm
  rintro ⟨seen, h⟩
  have hf : forced full adm = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun r ⟨w, hw, he⟩ => ?_
    change (false ∈ w ↔ true ∈ w) at hw
    have hr : r ∈ {s | s ∈ full ∧ s ⊆ w} := he ▸ rfl
    have hboth : false ∈ w ∧ true ∈ w := by
      rcases hr.1 with rfl | rfl
      · exact ⟨hr.2 rfl, hw.1 (hr.2 rfl)⟩
      · exact ⟨hw.2 (hr.2 rfl), hr.2 rfl⟩
    have h1 : ({false} : Set Bool) ∈ ({r} : Set (Set Bool)) :=
      he ▸ ⟨.inl rfl, Set.singleton_subset_iff.2 hboth.1⟩
    have h2 : ({true} : Set Bool) ∈ ({r} : Set (Set Bool)) :=
      he ▸ ⟨.inr rfl, Set.singleton_subset_iff.2 hboth.2⟩
    have := (Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm
    simp [Set.ext_iff] at this
  obtain ⟨rfl, hx⟩ := isLeast_exact_iff.1 h
  rw [hf] at hx
  obtain ⟨s, hs, -⟩ := (hx.2 Set.univ (by simp [adm])).1 ⟨{false}, by simp [full], Set.subset_univ _⟩
  exact hs

end Cascade.Inspection.HiddenConditions.RouteCriterion
