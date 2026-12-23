import CascadeMemory.Language.PatternSummaries.Separations

/-!
# The fewest constituents behind given co-occurrences

The least number of constituents with the co-occurrences of a description is the number of its maximal patterns: the
facets of its co-occurrence complex, if some pattern is nonempty.  If only the pairs are given,
over one inventory, each constituent realizes a square `T ×ˢ T` that includes the diagonal, so what counts is a cover by squares, which exists exactly for a
symmetric relation with a loop at each member of a pair.  Rectangles, as for two inventories (`realizable_iff_rectCover`),
cover more relations.
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

theorem isLeast_card_of_conj {F X : Type} [Fintype F] [DecidableEq F] [Fintype X] (t : X → Finset F) :
    IsLeast {k | ∃ u : Fin k → Finset F, ∀ S, (∃ x, S ⊆ t x) ↔ ∃ y, S ⊆ u y} (maxPat (supp t)).card := by
  constructor
  · refine ⟨fun i => ((maxPat (supp t)).equivFin.symm i).1, (conj_iff_down _ _).2 ?_⟩
    rw [← down_maxPat (supp t)]
    congr 1
    ext T
    rw [mem_supp]
    exact ⟨fun h => ⟨(maxPat (supp t)).equivFin ⟨T, h⟩, by simp⟩, fun ⟨i, h⟩ => h ▸ Subtype.prop _⟩
  · rintro k ⟨u, hu⟩
    rw [(conj_iff_maxPat t u).1 hu]
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

variable {F : Type} [DecidableEq F]

theorem realizable_iff_squareCover (k : ℕ) (R : Finset (F × F)) :
    (∃ t : Fin k → Finset F, realized t t = R) ↔
      ∃ C : Finset (Finset F), C.card ≤ k ∧ C.biUnion (fun T => T ×ˢ T) = R := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨univ.image t, card_image_le.trans (by simp), by simp [realized, image_biUnion]⟩
  · rintro ⟨C, hk, rfl⟩
    obtain ⟨g, hg⟩ := exists_fin_enum C hk
    refine ⟨fun i => (g i).getD ∅, ?_⟩
    ext ⟨x, y⟩
    simp only [realized, mem_biUnion, mem_univ, true_and, mem_product, hg]
    constructor
    · rintro ⟨i, h⟩
      cases hi : g i with
      | none => simp [hi] at h
      | some T => exact ⟨T, ⟨i, hi⟩, by simpa [hi] using h⟩
    · rintro ⟨T, ⟨i, hi⟩, h⟩
      exact ⟨i, by simpa [hi] using h⟩

theorem exists_realized_self_iff (R : Finset (F × F)) :
    (∃ (k : ℕ) (t : Fin k → Finset F), realized t t = R) ↔ ∀ p q, (p, q) ∈ R → (q, p) ∈ R ∧ (p, p) ∈ R := by
  constructor
  · rintro ⟨k, t, rfl⟩ p q
    simp only [realized, mem_biUnion, mem_univ, true_and, mem_product]
    exact fun ⟨i, h, h'⟩ => ⟨⟨i, h', h⟩, i, h, h⟩
  · intro h
    refine ⟨_, (realizable_iff_squareCover _ R).2 ⟨R.image fun z => {z.1, z.2}, le_rfl, ?_⟩⟩
    ext ⟨x, y⟩
    simp only [mem_biUnion, mem_image, Prod.exists, mem_product]
    constructor
    · rintro ⟨_, ⟨p, q, hpq, rfl⟩, hx, hy⟩
      obtain ⟨hqp, hpp⟩ := h p q hpq
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | assumption | exact (h _ _ hqp).2
    · exact fun hxy => ⟨_, ⟨x, y, hxy, rfl⟩, by simp, by simp⟩

/-- With one inventory the constituents `{P}` and `{Q}` need two rectangles, for the diagonal; between the inventories
`{P}` and `{Q}` they realize nothing. -/
theorem Separations.diagonal_needs_two : realized sitA sitA = {(0, 0), (1, 1)} ∧
    (∀ a b : Fin 1 → Finset (Fin 2), realized a b ≠ {(0, 0), (1, 1)}) ∧
    realized (fun i => sitA i ∩ {0}) (fun i => sitA i ∩ {1}) = ∅ := by decide

theorem Separations.rectangles_not_squares :
    (∃ a b : Fin 2 → Finset (Fin 2), realized a b = {(0, 1), (1, 0)}) ∧
      ¬ ∃ (k : ℕ) (t : Fin k → Finset (Fin 2)), realized t t = {(0, 1), (1, 0)} :=
  ⟨⟨![{0}, {1}], ![{1}, {0}], by decide⟩, fun h => by simpa using (exists_realized_self_iff _).1 h 0 1 (by simp)⟩

end Cascade.Language.PatternSummaries
