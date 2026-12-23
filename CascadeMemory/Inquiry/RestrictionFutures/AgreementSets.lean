import CascadeMemory.Inquiry.RestrictionFutures.Compression
import Mathlib.Order.UpperLower.Closure

/-!
# The invariant of restriction futures under an indexed family of evidence

For evidence sets `E k` and a downward-closed issue, the futures of a family under words of the `E k` are
determined by the finite sets of indices that some non-resolving part satisfies together
(`rfutRep_range_iff_agreementSets`).  Observations with outcomes in different types `O i` are the case
`E ⟨i, v⟩ = os i ⁻¹' {v}` over `Σ i, O i`; one outcome type is the case over `ι × O` (`famCells_eq_range`), where a
partition issue with some answer gives the valued agreement catalogue `DC` (`agreementSets_partIssue_eq_DC`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.AgreementSets

open _root_.Inquiry.Resolution RestrictionFutures Compression

variable {W κ : Type}

/-- The finite sets of evidence indices satisfied throughout some non-resolving part of `Γ`. -/
def agreementSets (E : κ → Set W) (I : Issue W) (Γ : Set W) : Set (Set κ) :=
  {F | F.Finite ∧ ∃ T ⊆ Γ, T ∉ I ∧ ∀ k ∈ F, T ⊆ E k}

theorem rfutRep_range_iff (E : κ → Set W) (I : Issue W) (Γ Γ' : Set W) :
    RFutRep (Set.range E) I Γ Γ' ↔
      ∀ F : Set κ, F.Finite → (Γ ∩ ⋂ k ∈ F, E k ∈ I ↔ Γ' ∩ ⋂ k ∈ F, E k ∈ I) := by
  constructor
  · intro h F hF
    have := h (hF.toFinset.toList.map E) (by simp)
    simpa [restrictWord_eq] using this
  · intro h l hl
    obtain ⟨m, rfl⟩ : l ∈ Set.range (List.map E) := by rw [Set.range_list_map]; exact hl
    simpa [restrictWord_eq] using h {k | k ∈ m} m.finite_toSet

theorem rfutRep_range_iff_agreementSets (E : κ → Set W) {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (Γ Γ' : Set W) :
    RFutRep (Set.range E) I Γ Γ' ↔ agreementSets E I Γ = agreementSets E I Γ' := by
  have key : ∀ Γ F, F ∈ agreementSets E I Γ ↔ F.Finite ∧ Γ ∩ ⋂ k ∈ F, E k ∉ I := fun Γ F =>
    and_congr_right fun _ => ⟨fun ⟨_, hT, hTI, h⟩ hI =>
      hTI (hdown _ _ (Set.subset_inter hT (Set.subset_iInter₂ h)) hI),
      fun h => ⟨_, Set.inter_subset_left, h, fun _ hk =>
        Set.inter_subset_right.trans (Set.biInter_subset_of_mem hk)⟩⟩
  simp only [rfutRep_range_iff, Set.ext_iff (a := agreementSets E I Γ), key, and_congr_right_iff, not_iff_not]

/-- For a partition issue the non-resolving parts may be taken to be pairs with different answers. -/
theorem agreementSets_partIssue {B : Type} [Nonempty B] (q : W → B) (E : κ → Set W) (Γ : Set W) :
    agreementSets E (partIssue q) Γ =
      {F | F.Finite ∧ ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ ∀ k ∈ F, x ∈ E k ∧ y ∈ E k} := by
  ext F
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, hTI, h⟩
    obtain ⟨x, hx, y, hy, hne⟩ := (notMem_partIssue_iff_pair q T).1 hTI
    exact ⟨x, hT hx, y, hT hy, hne, fun k hk => ⟨h k hk hx, h k hk hy⟩⟩
  · rintro ⟨x, hx, y, hy, hne, h⟩
    exact ⟨{x, y}, Set.pair_subset hx hy,
      (notMem_partIssue_iff_pair q _).2 ⟨x, by simp, y, by simp, hne⟩,
      fun k hk => Set.pair_subset (h k hk).1 (h k hk).2⟩

theorem famCells_eq_range {ι O : Type} (os : ι → W → O) :
    famCells os = Set.range fun p : ι × O => os p.1 ⁻¹' {p.2} := by
  ext E; simp [famCells, eq_comm]

theorem agreementSets_partIssue_eq_DC {ι O B : Type} [Nonempty B] (q : W → B) (os : ι → W → O) (Γ : Set W) :
    agreementSets (fun p : ι × O => os p.1 ⁻¹' {p.2}) (partIssue q) Γ = DC q os Γ := by
  rw [agreementSets_partIssue]
  ext F
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hne, h⟩
    exact ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, h⟩
  · rintro ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, h⟩
    exact ⟨x, hx, y, hy, hne, h⟩

theorem DC_eq_lowerClosure {ι O B : Type} [Finite ι] (q : W → B) (os : ι → W → O) (Γ : Set W) :
    DC q os Γ = lowerClosure (VDC q os Γ) := by
  ext F
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, ⟨x, -, y, -, -, rfl⟩, hF⟩ := h
  exact (Set.finite_range fun i => (i, os i x)).subset fun p hp => ⟨p.1, Prod.ext rfl (hF hp).1⟩

end Cascade.Inquiry.RestrictionFutures.AgreementSets
