import CascadeMemory.Organization.Correspondence.Wholes
import CascadeMemory.Family.Expansion.ConsequentialRefinement

/-!
# Retained descriptions that support a correction after an identification

An identification replaces a state `σ` by `ι σ`.  A correction asks for answers `L σ` that depend on the original state.
The value `ι σ` together with a retained description `r σ` supports the correction exactly when `(ι, r)` resolves `L`
(`Cascade.Observation.Resolves`), that is, when `σ` and `σ'` in `Γ` with `ι σ = ι σ'` and `r σ = r σ'` have
`L σ = L σ'` (`Cascade.Family.Expansion.Refinement.resolves_pair_iff_kernel`).

* If `ι` is constant, every supporting description separates what `L` separates, and `L` itself is the coarsest one
  (`isGreatest_ker` in `MinimalDescriptionCriterion`).
* In general there may be no coarsest supporting description: on four states, where `ι` merges `{0,1}` and `{2,3}` and
  `L` separates `0` from `1` and `2` from `3`, two supporting descriptions have no common coarsening that supports `L`
  (`no_coarsest_retained`).

If the wholes satisfy the pair law, adjoining a whole with contents `S` breaks it exactly when some old whole contains
two distinct members of `S` (`adjoin_pairLaw_iff`).
-/

namespace Cascade.Withdrawal.Records.Correction

open Cascade.Observation (Resolves)
open Family.Expansion.Refinement (resolves_pair_iff_kernel)

section Correction

theorem no_coarsest_retained :
    let ι : Fin 4 → ℕ := fun i => i.val / 2
    let L : Fin 4 → ℕ := fun i => i.val % 2
    let r₁ : Fin 4 → ℕ := fun i => i.val % 2
    let r₂ : Fin 4 → ℕ := fun i => (i.val / 2 + i.val % 2) % 2
    Resolves Set.univ (fun i => (ι i, r₁ i)) L ∧ Resolves Set.univ (fun i => (ι i, r₂ i)) L ∧
      ∀ (D : Type) (r : Fin 4 → D), (∀ i j, r₁ i = r₁ j → r i = r j) →
        (∀ i j, r₂ i = r₂ j → r i = r j) → ¬ Resolves Set.univ (fun i => (ι i, r i)) L := by
  intro ι L r₁ r₂
  refine ⟨?_, ?_, fun D r h₁ h₂ hs => ?_⟩
  · exact resolves_pair_iff_kernel.2 fun _ _ _ _ _ hr => hr
  · refine resolves_pair_iff_kernel.2 fun i _ j _ hι hr => ?_
    revert hι hr; revert i j; decide
  · have e31 : r 3 = r 1 := h₁ 3 1 (by decide)
    have e01 : r 0 = r 1 := (h₂ 0 3 (by decide)).trans e31
    have := resolves_pair_iff_kernel.1 hs 0 trivial 1 trivial (by decide) e01
    exact absurd this (by decide)

end Correction

section PairLawAdjoin

variable {M W : Type}

theorem adjoin_pairLaw_iff (I : M → W → Prop) (S : Set M) (hI : Organization.Correspondence.Wholes.PairLaw I) :
    Organization.Correspondence.Wholes.PairLaw (Organization.Correspondence.Wholes.adjoin I S) ↔
      ∀ a b w, a ≠ b → a ∈ S → b ∈ S → I a w → I b w → False := by
  constructor
  · intro h a b w hab ha hb hawI hbwI
    exact absurd (h a b none (some w) hab ha hb hawI hbwI) (by simp)
  · intro h a b u v hab hau hbu hav hbv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some w => exact (h a b w hab hau hbu hav hbv).elim
    | some u =>
      cases v with
      | none => exact (h a b u hab hav hbv hau hbu).elim
      | some v => exact congrArg some (hI a b u v hab hau hbu hav hbv)

end PairLawAdjoin

end Cascade.Withdrawal.Records.Correction
