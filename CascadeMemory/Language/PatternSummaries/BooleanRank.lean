import CascadeMemory.Language.PatternSummaries.Separations

/-!
# Constituents realizing a relation are the inner index of a Boolean factorization

`R` is realized by `k` constituents, each with a set of elements of `A` and a set of elements of `B`, iff its 0/1
matrix is a Boolean product of an `A × k` and a `k × B` matrix.  So the least such `k`, the rectangle cover number of
`R` (`realizable_iff_rectCover`), is the Boolean (Schein) rank of the matrix.
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

theorem realizable_iff_boolean_product {A B : Type} [DecidableEq A] [DecidableEq B] (k : ℕ) (R : Finset (A × B)) :
    (∃ (a : Fin k → Finset A) (b : Fin k → Finset B), realized a b = R) ↔
      ∃ (U : A → Fin k → Prop) (V : Fin k → B → Prop), ∀ x y, (x, y) ∈ R ↔ ∃ i, U x i ∧ V i y := by
  classical
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun x i => x ∈ a i, fun i y => y ∈ b i, fun x y => by simp [realized]⟩
  · rintro ⟨U, V, h⟩
    refine ⟨fun i => (R.image Prod.fst).filter (U · i), fun i => (R.image Prod.snd).filter (V i ·),
      ext fun ⟨x, y⟩ => ?_⟩
    simp only [realized, mem_biUnion, mem_univ, true_and, mem_product, mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hx⟩, _, hy⟩
      exact (h x y).2 ⟨i, hx, hy⟩
    · intro hR
      obtain ⟨i, hx, hy⟩ := (h x y).1 hR
      exact ⟨i, ⟨mem_image_of_mem _ hR, hx⟩, mem_image_of_mem _ hR, hy⟩

end Cascade.Language.PatternSummaries
