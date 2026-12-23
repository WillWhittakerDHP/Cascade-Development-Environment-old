import CascadeMemory.Form.Glue.Windows.CompatibleWithoutWhole

/-!
# The row-cover hypothesis of `exists_common_iff_bounded`

The segment lengths of the inspections with no full rows have no common eventual bound (`rowless_unbounded`), yet the
all-dark assignment is allowed at every one of them (`rowless_not_refuting`).  So a common assignment and a common
eventual bound on the segment lengths are not equivalent for every family (`title_criterion_needs_row_cover`).  They
are when every row is seen in full by some member (`exists_common_iff_bounded`); `exists_common_iff` bounds the lengths
only on the rows that some member sees in full, and needs no hypothesis.
-/

namespace Cascade.Form.Glue.Windows.CompatibleWithoutWhole.Limits

open Filter

theorem dark_allowed_of_F_empty (I : Inspection) (h : I.F = ∅) :
    Allowed I (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro r c c' _ _ h1 _; simp at h1
  · intro r hr; simp [h] at hr

theorem rowless_unbounded :
    ¬ ∃ p : ℕ → ℕ, ∀ I ∈ {I : Inspection | I.F = ∅}, I.ℓ ≤ᶠ[atTop] p := by
  rintro ⟨p, hp⟩
  have h := hp ⟨∅, fun r => p r + 1⟩ rfl
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

theorem rowless_not_refuting :
    ∃ g : ℕ × ℕ → Bool, ∀ I ∈ {I : Inspection | I.F = ∅}, Allowed I g :=
  ⟨fun _ => false, fun I hI => dark_allowed_of_F_empty I hI⟩

theorem title_criterion_needs_row_cover :
    ¬ ∀ J : Set Inspection,
      ((∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p) := by
  intro h
  exact rowless_unbounded ((h _).1 rowless_not_refuting)

end Cascade.Form.Glue.Windows.CompatibleWithoutWhole.Limits
