import CascadeMemory.MinimalFailure.Fit.Occurrences

/-!
# One hypothesis with finitely many values per round

For one hypothesis with at most `k` admissible values per round, the bound `k + 1` of `finC_minFail_card_le` is attained:
`k + 1` rounds, each allowing all of `k + 1` values but its own.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

theorem finC_allButOne (k : ℕ) :
    MinFail (finC fun (_ : Unit) (j : Fin (k + 1)) => univ.erase j) univ ∧
      ∀ j : Fin (k + 1), (univ.erase j).card = k :=
  ⟨⟨fun ⟨_, x, hx⟩ => by simpa [finC] using hx x (mem_univ x),
    fun r _ => ⟨(), r, fun i hi => by simpa [finC, eq_comm] using hi⟩⟩, by simp⟩

end Cascade.MinimalFailure
