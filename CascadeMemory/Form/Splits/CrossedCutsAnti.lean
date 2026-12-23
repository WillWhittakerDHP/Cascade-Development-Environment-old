import CascadeMemory.Form.Splits.CrossedCuts

/-!
# Three cases that distinguish an AND and an OR root: the anti-diagonal cells

`three_cases` for witnessed flips in the cells `b` and `c` instead of `a` and `d`, by exchanging the two columns
(`a ↔ b`, `c ↔ d`).
-/
namespace Cascade.Form.Splits.CrossedCuts

variable {A B C D : Type}

theorem three_cases_anti (f : A → B → Bool) (g : C → D → Bool) (p : A → C → Bool)
    (q : B → D → Bool) (b₀ b₁ b₂ : B) (a₀ a₁ : A) (d₀ d₁ : D) (c₀ c₁ c₂ : C)
    (h₀ : colOr p q a₀ b₀ c₂ d₁ = false) (h₁ : colOr p q a₀ b₁ c₂ d₁ = true)
    (h₂ : colOr p q a₁ b₂ c₀ d₀ = false) (h₃ : colOr p q a₁ b₂ c₁ d₀ = true) :
    (colOr p q a₁ b₀ c₀ d₁, colOr p q a₁ b₀ c₁ d₁, colOr p q a₁ b₁ c₀ d₁)
        = (false, true, true) ∧
    (rowAnd f g a₁ b₀ c₀ d₁, rowAnd f g a₁ b₀ c₁ d₁, rowAnd f g a₁ b₁ c₀ d₁)
        ≠ (false, true, true) := by
  have := three_cases (A := B) (B := A) (C := D) (D := C)
    (fun b a => f a b) (fun d c => g c d) (fun b d => q b d) (fun a c => p a c)
    b₀ b₁ b₂ a₀ a₁ d₀ d₁ c₀ c₁ c₂
    (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [colOr, Bool.or_comm] at h₀ h₁ h₂ h₃ ⊢ <;> assumption)
  simpa [Triple, colOr, rowAnd, Bool.or_comm, Bool.and_comm] using this

end Cascade.Form.Splits.CrossedCuts
