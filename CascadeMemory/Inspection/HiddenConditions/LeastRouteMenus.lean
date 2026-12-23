import CascadeMemory.Inspection.HiddenConditions.RouteCriterion

/-!
# When a least exact menu of monitored routes exists

A menu taken from the full routes is exact on the admitted passing sets iff it holds a passing route wherever one
passes, since a passing monitored route is always a leak.  A route lies in every exact menu iff somewhere it is the only
one passing.  These routes form the least exact menu if they are exact, and otherwise there is none.  No finiteness is
assumed.  This is a hitting condition on the routes passing at each leaking case, while a menu of tests has to separate
the pairs of cases with different answers.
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

end Cascade.Inspection.HiddenConditions.RouteCriterion
