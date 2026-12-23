import CascadeMemory.ChoiceSystem.Simulation.Certificates
import CascadeMemory.Inquiry.Horizons.FiniteSurvival

/-!
# A lexicographic ranking

With a countdown available at every state of the descending chains, the pairs `(2, 0)` at the start,
`(1, i)` at `R i` and `(0, j)` at countdown `j`, ordered lexicographically, certify that the start is lost.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation.Examples.DescendingChains

open Inquiry.Horizons.FiniteSurvival (extend)

/-- `(2, 0)` at the start, `(1, i)` at `R i`, `(0, j)` at countdown `j`. -/
def lexRank : Option ℕ ⊕ ℕ → ℕ ×ₗ ℕ
  | .inl none => toLex (2, 0)
  | .inl (some i) => toLex (1, i)
  | .inr j => toLex (0, j)

theorem lexRank_isCert : IsCert (extend M) Set.univ fun a b => lexRank a < lexRank b := by
  rintro ((_ | i) | j) - - (c | k) h
  · exact ⟨_, ⟨_, rfl, rfl⟩, trivial, Prod.Lex.toLex_lt_toLex.2 (.inl (by simp))⟩
  · exact ⟨_, rfl, trivial, Prod.Lex.toLex_lt_toLex.2 (.inl (by simp))⟩
  · obtain rfl : i = c + 1 := h
    exact ⟨_, ⟨_, rfl, rfl⟩, trivial, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, c.lt_succ_self⟩)⟩
  · exact ⟨_, rfl, trivial, Prod.Lex.toLex_lt_toLex.2 (.inl (by simp))⟩
  · exact h.elim
  · obtain rfl : j = k + 1 := h
    exact ⟨_, rfl, trivial, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, k.lt_succ_self⟩)⟩

end Cascade.ChoiceSystem.Simulation.Examples.DescendingChains
