import CascadeMemory.Choice.Transversal.SufficientChoiceSize
import CascadeMemory.Family.UpperSets.UniformMenus

/-!
# The comparisons that a decision turns on

Call `K` pivotal for a decision when some rival `V` and `insert K V` are both in the class and are decided differently.
Every menu that settles the decision has all pivotal comparisons.  Over the upper sets of a finite order that lie between
`L` and `H` these are also enough (`settles_interval_iff`), so each decision has a least settling menu there, whatever the
decision: the minimal members, whether a premise is essential or relevant, the survival of a loss.  Its size is the least
number of runs for a menu fixed in advance, and a decision can be read from whole-source comparisons, or from deletions of
bounded size, exactly when its pivotal comparisons are among them.  For the family itself, with
`L ⊆ H` upper sets, the menu is `H \ L` (`Cascade.Family.UpperSets.UniformMenus.forall_determinesIn_interval_iff`).
Outside such classes there can be several minimal menus (`settles_UaUb_iff`).

Choosing comparisons one at a time can need fewer (`Cascade.Choice.Transversal.Examples.FollowPath`), but only so many:
if some strategy settles the decision within `n` comparisons, some menu of at most `2 ^ n - 1` settles it
(`Cascade.Choice.Transversal.exists_sufficient_card_le_of_settleable`), so at most `2 ^ n - 1` comparisons are pivotal.

When one comparison cannot be run and the others determine its result, those that change it by one element do
(`mem_iff_of_neighbours`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Family.UpperSets.Boundary

section Order

variable {X D : Type} [PartialOrder X] [Finite X] {L H M : Set X}

private theorem eq_of_subset {d : Set X → D} (h : ∀ V K, V ∈ Interval L H → insert K V ∈ Interval L H →
    d (insert K V) ≠ d V → K ∈ M) {U : Set X} (hU : U ∈ Interval L H) (n : ℕ) : ∀ V ∈ Interval L H, V ⊆ U →
      Agree M U V → (U \ V).ncard = n → d U = d V := by
  induction n with
  | zero =>
    intro V _ hVU _ hn
    rw [hVU.antisymm (Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero (Set.toFinite _)).1 hn))]
  | succ n ih =>
    intro V hV hVU hA hn
    obtain ⟨K, hK⟩ := (Set.toFinite (U \ V)).exists_maximal (Set.nonempty_of_ncard_ne_zero (by omega))
    have hKM : K ∉ M := fun hM => hK.1.2 ((hA K hM).1 hK.1.1)
    have hV' : insert K V ∈ Interval L H := by
      refine ⟨?_, hV.2.1.trans (Set.subset_insert _ _), Set.insert_subset (hU.2.2 hK.1.1) hV.2.2⟩
      rintro S T hle (rfl | hS)
      · by_cases hT : T ∈ V
        exacts [.inr hT, .inl ((hK.2 ⟨hU.1 hle hK.1.1, hT⟩ hle).antisymm hle)]
      · exact .inr (hV.1 hle hS)
    refine (ih _ hV' (Set.insert_subset hK.1.1 hVU) (fun T hT => (hA T hT).trans
      (or_iff_right fun (e : T = K) => hKM (e ▸ hT)).symm) ?_).trans (by_contra fun hd => hKM (h V K hV hV' hd))
    rw [← Set.union_singleton, ← Set.sdiff_sdiff, Set.ncard_sdiff_singleton_of_mem hK.1, hn, Nat.add_sub_cancel]

theorem settles_interval_iff {d : Set X → D} : Settles (Interval L H) M d ↔
    ∀ V K, V ∈ Interval L H → insert K V ∈ Interval L H → d (insert K V) ≠ d V → K ∈ M := by
  constructor
  · intro h V K hV hV' hd
    by_contra hK
    exact hd (h _ hV' _ hV fun T hT => or_iff_right fun (e : T = K) => hK (e ▸ hT))
  · intro h U hU V hV hA
    have hI : U ∩ V ∈ Interval L H :=
      ⟨hU.1.inter hV.1, Set.subset_inter hU.2.1 hV.2.1, Set.inter_subset_left.trans hU.2.2⟩
    exact (eq_of_subset h hU _ _ hI Set.inter_subset_left
      (fun K hK => ⟨fun h => ⟨h, (hA K hK).1 h⟩, And.left⟩) rfl).trans
      (eq_of_subset h hV _ _ hI Set.inter_subset_right (fun K hK => ⟨fun h => ⟨(hA K hK).2 h, h⟩, And.right⟩) rfl).symm

end Order

/-- There are as many neighbours of `K₀` as elements, so this many comparisons are enough. -/
theorem mem_iff_of_neighbours {α : Type} {K₀ : Set α} {U : Set (Set α)} (hU : IsUpperSet U)
    (h : ∀ V, IsUpperSet V → Agree {K₀}ᶜ U V → (K₀ ∈ U ↔ K₀ ∈ V)) {V : Set (Set α)} (hV : IsUpperSet V)
    (hA : Agree (Set.range fun i => symmDiff K₀ {i}) U V) : K₀ ∈ U ↔ K₀ ∈ V := by
  by_cases hK : K₀ ∈ U
  · refine iff_of_true hK (by_contra fun hKV => ?_)
    have hmin : K₀ ∈ minimals U := ⟨hK, fun T hT hle i hi => by_contra fun hiT => hKV (hV (fun x hx => by grind)
      ((hA _ ⟨i, rfl⟩).1 (hU (fun x hx => by grind [hle hx]) hT)))⟩
    exact ((h _ (isUpperSet_diff_minimal hU hmin) fun T hT => ⟨fun h => ⟨h, hT⟩, And.left⟩).1 hK).2 rfl
  · refine iff_of_false hK fun hKV => ?_
    have hmax : K₀ ∈ maximalsCompl U := ⟨hK, fun T hT hle i hi => by_contra fun hiK => hT (hU (fun x hx => by grind [@hle x])
      ((hA _ ⟨i, rfl⟩).2 (hV (fun x hx => by grind) hKV)))⟩
    exact hK ((h _ (isUpperSet_insert_maximal hU hmax) fun T hT => (or_iff_right hT).symm).2 (.inl rfl))

end Cascade.Support.Comparisons
