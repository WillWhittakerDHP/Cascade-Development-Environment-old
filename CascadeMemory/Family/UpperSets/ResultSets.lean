import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Infinite

/-!
# Which results fix an upper set, without finiteness

Over a preorder, results that some upper set fits are fitted by exactly one when every point lies above a positive or
below a negative result (`existsUnique_fits_iff`).  In a partial order the results that fix `U` include its boundary
(`boundary_subset_of_determines`), and the boundary is enough when every member lies above a minimal member and every
non-member below a maximal non-member (`determines_iff_of_boundary`).  Without that there may be no least set of results
fixing `U`: for the infinite sets of naturals any one result can be dropped, but not all (`no_least_determining`).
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

variable {α : Type*} [PartialOrder α] {U D : Set α}

theorem boundary_subset_of_determines (hU : IsUpperSet U) (h : Determines D U) : boundary U ⊆ D := by
  rintro K (hK | hK) <;> by_contra hD
  · have := h _ (isUpperSet_diff_minimal hU hK) (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; grind)
    exact (this.symm.subset hK.1).2 rfl
  · have := h _ (isUpperSet_insert_maximal hU hK) (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]; grind)
    exact hK.1 (this.subset (.inl rfl))

theorem determines_iff_of_boundary (hU : IsUpperSet U) (h1 : ∀ x ∈ U, ∃ m ∈ minimals U, m ≤ x)
    (h2 : ∀ x ∉ U, ∃ n ∈ maximalsCompl U, x ≤ n) : Determines D U ↔ boundary U ⊆ D := by
  refine ⟨boundary_subset_of_determines hU, fun hD V hV he => Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra hn
    obtain ⟨n, hn, hle⟩ := h2 x hn
    exact hn.1 (he.subset ⟨hV hle hx, hD (.inr hn)⟩).1
  · obtain ⟨m, hm, hle⟩ := h1 x hx
    exact hV hle (he.superset ⟨hm.1, hD (.inl hm)⟩).1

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
