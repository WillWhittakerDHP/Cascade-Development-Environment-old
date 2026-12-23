import CascadeMemory.Inquiry.DisturbingTests.DestructiveSettling
import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import Mathlib.Tactic

/-!
# Counterfactual readings, and the comparison of first tests

* With a correlated original family, the actual record determines what an action never performed would have read
  (`counterfactual_C_determined`).
* A first test can leave some strategy for every two-valued target and still not for every target: `E` does so, on
  three states, while the rival `K` tells all three apart (`FirstTestOrder`).

When a list replaces every strategy is in `AdaptivePlans.Model.refines_of_greatest`.
-/

namespace Cascade.Inquiry.DisturbingTests.DestructiveSettling

/-! ### A counterfactual reading determined by the record -/

/-- Original family `{x | b = c}` as an initial cell. -/
def Hbc : Cell := H0.filter fun p => p.1.2.1 == p.1.2.2

/-- Actual history: `B` performed, reading `y`. Alternative history: `C` performed instead
(shared prefix empty). Every original still compatible with the record would have given
`C`-reading `y`: the record determines the counterfactual reading although no shared step
bears on it (`Hbc` alone leaves the `C` reading open). -/
theorem counterfactual_C_determined (y : Bool) :
    ∀ p ∈ step .B y Hbc, Test.read .C p.1 = y := by
  cases y <;> decide

theorem counterfactual_C_open_at_branch :
    (∃ p ∈ Hbc, Test.read .C p.1 = false) ∧ (∃ p ∈ Hbc, Test.read .C p.1 = true) := by
  decide

end Cascade.Inquiry.DisturbingTests.DestructiveSettling

/-! ### Three states on which two-valued targets do not decide between two first tests

The order of first tests compares what strategies beginning with each can tell apart
(`AdaptivePlans.Model.Dominates`). A test without any effect would not do in place of `E`: it dominates every test
(`AdaptivePlans.Model.dominates_of_effect_id`). -/

namespace Cascade.Inquiry.DisturbingTests.DestructiveSettling.FirstTestOrder

open AdaptivePlans (Model)

inductive T3 | K | E | D (m : Fin 3)

/-- States are a number and a flag, raised by `E`. `E` reads a constant and raises
the flag; `K` reads the number only while the flag is down; `D m` reads whether the number is `m` and sends every state
to `(0, true)`. The original family is the states with the flag down. -/
def readR : T3 → Fin 3 × Bool → ℕ
  | .E, _ => 0
  | .K, (x, f) => if f then 0 else x.val
  | .D m, (x, _) => if x = m then 1 else 0

def effR : T3 → Fin 3 × Bool → Fin 3 × Bool
  | .E, (x, _) => (x, true)
  | .D _, _ => (0, true)
  | _, s => s

def model : Model (Fin 3 × Bool) T3 ℕ := ⟨readR, effR⟩

/-- From three flagged states with distinct values no strategy separates all three. -/
theorem flagged_not_separated : ∀ (t : AdaptivePlans.Tree T3 ℕ) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
    model.run t (i, true) = model.run t (j, true) ∨
    model.run t (i, true) = model.run t (k, true) ∨
    model.run t (j, true) = model.run t (k, true) := by
  intro t
  induction t with
  | stop => intro _ _ _ _ _ _; left; rfl
  | ask e c ih =>
    intro i j k hij hik hjk
    cases e with
    | E => simpa [Model.run, model, readR, effR] using ih 0 i j k hij hik hjk
    | K => simpa [Model.run, model, readR, effR] using ih 0 i j k hij hik hjk
    | D m =>
      by_cases hi : i = m
      · subst hi
        right; right
        simp [Model.run, model, readR, effR, Ne.symm hij, Ne.symm hik]
      · by_cases hj : j = m
        · subst hj; right; left; simp [Model.run, model, readR, effR, hi, Ne.symm hjk]
        · left; simp [Model.run, model, readR, effR, hi, hj]

/-- No strategy beginning with `E` tells the whole family apart. -/
theorem not_discrete_after_E (c : ℕ → AdaptivePlans.Tree T3 ℕ) :
    ¬ Function.Injective fun i : Fin 3 => model.run (.ask .E c) (i, false) := by
  intro hinj
  have h := flagged_not_separated (c 0) 0 1 2 (by decide) (by decide) (by decide)
  rcases h with h | h | h
  · exact absurd (@hinj 0 1 (by simp only [Model.run, model, readR, effR]; rw [h])) (by decide)
  · exact absurd (@hinj 0 2 (by simp only [Model.run, model, readR, effR]; rw [h])) (by decide)
  · exact absurd (@hinj 1 2 (by simp only [Model.run, model, readR, effR]; rw [h])) (by decide)

theorem discrete_after_K :
    Function.Injective fun i : Fin 3 => model.run (.ask .K fun _ => .stop) (i, false) := by
  decide

/-- The strategy "`E`, then `D m`". -/
def eThenD (m : Fin 3) : AdaptivePlans.Tree T3 ℕ := .ask .E fun _ => .ask (.D m) fun _ => .stop

/-- Every Boolean target on the family is settled by some strategy starting with `E`. -/
theorem every_boolean_target_after_E : ∀ g : Fin 3 → Bool,
    ∃ m : Fin 3, ∀ i j : Fin 3,
      model.run (eThenD m) (i, false) = model.run (eThenD m) (j, false) → g i = g j := by
  decide

end Cascade.Inquiry.DisturbingTests.DestructiveSettling.FirstTestOrder
