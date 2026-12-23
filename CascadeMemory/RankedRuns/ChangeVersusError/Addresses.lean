import CascadeMemory.RankedRuns.ChangeVersusError.Threshold

/-!
# Reports about a part of the subject, or made under a condition

Two reports whose contents exclude each other are reconciled in a run only by a change between their dates or by
declaring one of them false (`mem_or_mem_or_ne_of_disjoint`). If the state gives a value `w k` for each address
`k` (a part of the subject, a condition of exposure, or a pair of both), a report that concerns only the addresses
in `A` is a dated report with content `A.pi S`. Such reports conflict only at a shared address, and everything
proved for ranked runs applies to them. A chance to read a report of a second address at a price is a pair of
dated reports (`cheapest_reading_eq`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

theorem mem_or_mem_or_ne_of_disjoint {r : J → RankedRuns.Report W n} {h : Run W n} {F : Finset J}
    (hF : Consistent r h F) {i j : J} (hd : Disjoint (r i).φ (r j).φ) :
    i ∈ F ∨ j ∈ F ∨ h (r i).t ≠ h (r j).t := by
  rw [hF i, hF j]
  by_contra! H
  exact Set.disjoint_left.1 hd H.1 (H.2.2 ▸ H.2.1)

section Addresses

variable {K : Type*} {X : K → Type*}

/-- An unchanging subject can make every report true iff at each address the reports about it share a value;
reports with no common address never conflict. -/
theorem exists_constant_consistent_iff (t : J → Fin (n + 1)) (A : J → Set K) (S : J → ∀ k, Set (X k))
    (e : J → ℕ∞) :
    (∃ w : ∀ k, X k, Consistent (fun j => ⟨t j, (A j).pi (S j), e j⟩) (fun _ : Fin (n + 1) => w) ∅) ↔
      ∀ k, ∃ x, ∀ j, k ∈ A j → x ∈ S j k := by
  simp only [Consistent, Finset.notMem_empty, false_iff, not_not, Set.mem_pi]
  exact ⟨fun ⟨w, h⟩ k => ⟨w k, fun j => h j k⟩,
    fun h => (Classical.skolem.1 h).imp fun w hw j k => hw k j⟩

/-- The two-report threshold with the test for overlap: a satisfiable pair of reports either agrees at every
shared address, and then nothing need change or be rejected, or is decided by the cheapest reconciling change. -/
theorem TwoReport.changed_mostPlausible_iff_overlap {c : (∀ k, X k) → (∀ k, X k) → ℕ∞} (hc : ∀ w, c w w = 0)
    {A B : Set K} {S T : ∀ k, Set (X k)} {e e' : ℕ∞} (hS : (A.pi S).Nonempty) (hT : (B.pi T).Nonempty) :
    (∃ h, MostPlausible (law c) (reports (A.pi S) (B.pi T) e e') h ∅) ↔
      (∀ k ∈ A ∩ B, (S k ∩ T k).Nonempty) ∨ gap c (A.pi S) (B.pi T) ≤ min e e' := by
  classical
  have key : (A.pi S ∩ B.pi T).Nonempty ↔ ∀ k ∈ A ∩ B, (S k ∩ T k).Nonempty := by
    refine ⟨fun ⟨w, h, h'⟩ k hk => ⟨w k, h k hk.1, h' k hk.2⟩, fun h => ?_⟩
    obtain ⟨u, hu⟩ := hS
    obtain ⟨v, hv⟩ := hT
    choose x hx using h
    refine ⟨fun k => if hk : k ∈ A ∩ B then x k hk else if k ∈ A then u k else v k, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hB : k ∈ B
      · simpa [hk, hB] using (hx k ⟨hk, hB⟩).1
      · simpa [hk, hB] using hu k hk
    · by_cases hA : k ∈ A
      · simpa [hk, hA] using (hx k ⟨hA, hk⟩).2
      · simpa [hA] using hv k hk
  rw [← key]
  by_cases hd : (A.pi S ∩ B.pi T).Nonempty
  · obtain ⟨w, hw⟩ := hd
    have h0 := gap_eq_zero_of_refl hc hw.1 hw.2
    exact iff_of_true (changed_mostPlausible_iff.2 ⟨⟨w, hw.1, w, hw.2, trivial⟩, by simp [h0]⟩) (.inl ⟨w, hw⟩)
  · rw [changed_mostPlausible_iff_of_refl hc (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hd))
      hS hT, or_iff_right hd]

end Addresses

open Classical in
/-- The cheapest of three readings of a report made at `t`: `φ` as declared, free; `φ'`, of another address, at
price `a`; or rejected, at price `e`. Two dated reports charge every run the same, so if the state distinguishes
the addresses, the ranking needs no address on the report. Which reading was used is not recorded. -/
theorem cheapest_reading_eq (t : Fin (n + 1)) (φ φ' : Set W) (a e : ℕ∞) (h : Run W n) :
    min (if h t ∈ φ then 0 else ⊤) (min (if h t ∈ φ' then a else ⊤) e) =
      pen ⟨t, φ, min a e⟩ h + pen ⟨t, φ ∪ φ', e - min a e⟩ h := by
  by_cases h1 : h t ∈ φ <;> by_cases h2 : h t ∈ φ' <;>
    simp [pen, h1, h2, add_tsub_cancel_of_le]

end Cascade.RankedRuns
