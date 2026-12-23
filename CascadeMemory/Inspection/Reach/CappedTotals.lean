import CascadeMemory.Inspection.Reach.Basic

/-!
# When clear readings leave the possible totals unchanged

For patterns within a finite set `U` with at most `c` affected, the totals still possible after all-clear readings are
those up to `c` that fit in the unexamined part of `U` under some placement.  On the floor with a shared mark that part
has 20 joists, so the totals are unchanged exactly when `c ≤ 20`.
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

variable {α : Type*} {U : Set α}

theorem clear_totals (hU : U.Finite) (L : Set (Set α)) (c : ℕ) :
    {n | ∃ P ∈ clearCompat L {P | P ⊆ U ∧ P.ncard ≤ c}, P.ncard = n} =
      {n | n ≤ c ∧ ∃ S ∈ L, n ≤ (U \ S).ncard} := by
  ext n
  constructor
  · rintro ⟨P, ⟨⟨hPU, hc⟩, S, hS, hd⟩, rfl⟩
    exact ⟨hc, S, hS, Set.ncard_le_ncard (Set.subset_sdiff.2 ⟨hPU, hd⟩) hU.sdiff⟩
  · rintro ⟨hc, S, hS, hn⟩
    obtain ⟨P, hP, rfl⟩ := Set.exists_subset_card_eq hn
    exact ⟨P, ⟨⟨hP.trans Set.sdiff_subset, hc⟩, S, hS, (Set.subset_sdiff.1 hP).2⟩, rfl⟩

theorem floor_totals_unchanged_iff (c : ℕ) :
    {n | ∃ P ∈ clearCompat (sharedL F G) {P | P ⊆ floor ∧ P.ncard ≤ c}, P.ncard = n} =
      {n | ∃ P ∈ {P | P ⊆ floor ∧ P.ncard ≤ c}, P.ncard = n} ↔ c ≤ 20 := by
  have hf : floor.Finite := Set.finite_Icc 1 26
  have hA : (floor \ (SAf : Set ℕ)).ncard = 20 := by
    rw [floor_eq, ← Finset.coe_sdiff, Set.ncard_coe_finset, card_floor_sdiff_SA]
  have hB : (floor \ (SBf : Set ℕ)).ncard = 20 := by
    rw [floor_eq, ← Finset.coe_sdiff, Set.ncard_coe_finset, card_floor_sdiff_SB]
  have h26 : floor.ncard = 26 := by rw [floor_eq, Set.ncard_coe_finset]; rfl
  have hprior := clear_totals hf {∅} c
  simp only [clearCompat, Set.mem_singleton_iff, exists_eq_left, Set.disjoint_empty, and_true, Set.sdiff_empty,
    h26, Set.setOf_mem_eq] at hprior
  have hL (n : ℕ) : (∃ S ∈ sharedL F G, n ≤ (floor \ S).ncard) ↔ n ≤ 20 := by
    constructor
    · rintro ⟨S, hS, hn⟩
      rcases mem_sharedL.1 hS with rfl | rfl
      · rwa [hA] at hn
      · rwa [hB] at hn
    · exact fun hn => ⟨SAf, mem_sharedL.2 (.inl rfl), by rwa [hA]⟩
  rw [hprior, clear_totals hf]
  simp only [hL, Set.ext_iff, Set.mem_setOf_eq]
  refine ⟨fun h => ?_, fun h n => by omega⟩
  by_contra hc
  have := h 21
  omega

end Cascade.Inspection.Reach
