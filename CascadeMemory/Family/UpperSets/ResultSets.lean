import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Infinite

/-!
# Which results fix an upper set, without finiteness

Over a preorder, results that some upper set fits are fitted by exactly one when every point lies above a positive or
below a negative result (`existsUnique_fits_iff`).  There may be no least set of results fixing an upper set: for the
infinite sets of naturals any one result can be dropped, but not all (`no_least_determining`).
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets.Boundary

open Support.Comparisons Withdrawal

theorem existsUnique_fits_iff {X : Type} [Preorder X] {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) :
    (∃! U, IsUpperSet U ∧ Fits P N U) ↔ ∀ K, K ∈ (upperClosure P : Set X) ∪ (lowerClosure N : Set X) := by
  simp only [← determined_iff h]
  constructor
  · rintro ⟨W, -, hW⟩ K U V hU hV hfU hfV
    rw [hW U ⟨hU, hfU⟩, hW V ⟨hV, hfV⟩]
  · exact fun H => ⟨_, ⟨(upperClosure P).upper, fits_up h⟩, fun V hV =>
      Set.ext fun K => H K V _ hV.1 (upperClosure P).upper hV.2 (fits_up h)⟩

theorem no_least_determining :
    (∀ S : Set ℕ, Determines {S}ᶜ infSets) ∧ ¬ ∃ D, IsLeast {D | Determines D infSets} D := by
  have key (S : Set ℕ) : Determines {S}ᶜ infSets := by
    intro V hV he
    have h (T) (hT : T ≠ S) : T ∈ V ↔ T ∈ infSets := by simpa [hT] using Set.ext_iff.1 he T
    ext T
    by_cases hT : T = S
    · subst hT
      constructor
      · intro hTV
        by_contra hfin
        obtain ⟨x, hx⟩ := (Set.not_infinite.1 hfin).exists_notMem
        exact (h _ (Set.insert_ne_self.2 hx)).1 (hV (Set.subset_insert x T) hTV)
          ((Set.not_infinite.1 hfin).insert x)
      · intro hinf
        obtain ⟨x, hx⟩ := Set.Infinite.nonempty hinf
        exact hV Set.sdiff_subset ((h (T \ {x}) fun e => (e.symm.subset hx).2 rfl).2
          (Set.Infinite.sdiff hinf (Set.finite_singleton x)))
    · exact h T hT
  refine ⟨key, fun ⟨D, hD, hl⟩ => ?_⟩
  have h0 : D = ∅ := Set.eq_empty_of_forall_notMem fun S hS => hl (key S) hS rfl
  have := hD ∅ isUpperSet_empty (by simp [h0])
  exact (this.superset (Set.infinite_univ : Set.univ ∈ infSets)).elim

end Cascade.Family.UpperSets.Boundary
