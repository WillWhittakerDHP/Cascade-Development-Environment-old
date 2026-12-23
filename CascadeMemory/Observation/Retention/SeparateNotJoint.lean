import CascadeMemory.Observation.Retention.DeclaredQuestions

/-!
# What sufficiency for separate repertoires leaves open

In the five-state example of `Examples.MixedOperationClasses` the summary `κ` fails already for the words over `false`,
and the operation `false` does not act through the present report (`summary_not_false_only`).  The summary `lam`
suffices for either pure repertoire, not for the mixture, and does not determine its own value after `true`
(`lam_separate_not_joint`).

Separate sufficiency fails to be joint also when the two repertoires commute and act on different coordinates of a
product (`Examples.ProductCarrier.separate_not_joint`).  Exchange of two operations up to the future for a
repertoire can be lost when the repertoire grows, even by an operation that commutes with them
(`Examples.NewReport.exchange_not_preserved`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention.Examples

open Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)

namespace MixedOperationClasses

theorem summary_not_false_only :
    κ 2 = κ 3 ∧ obs 2 = obs 3 ∧ obs (act 2 false) ≠ obs (act 3 false) ∧
      ¬ ∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({false} : Set Bool)) →
        obs (runOps act s w) = r (κ s) w := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rw [summary_suffices_iff]
  exact fun h => absurd (h 2 3 rfl [false] (by simp)) (by decide)

/-- The summary that keeps the states `2` and `4` and merges the others. -/
def lam : Fin 5 → Fin 3 := ![0, 0, 1, 0, 2]

theorem lam_separate_not_joint :
    (∀ b : Bool, ∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({b} : Set Bool)) →
        obs (runOps act s w) = r (lam s) w) ∧
      (¬ ∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({true} ∪ {false} : Set Bool)) →
        obs (runOps act s w) = r (lam s) w) ∧
      lam 0 = lam 1 ∧ lam (act 0 true) ≠ lam (act 1 true) := by
  simp only [summary_suffices_iff]
  refine ⟨?_, fun h => not_fut_ab (h 0 1 rfl), rfl, by decide⟩
  rintro (_ | _) s s' h
  · refine le_fut (fun s s' => lam s = lam s') (by decide) ?_ h
    rintro s s' o rfl; revert s s'; decide
  · refine le_fut (fun s s' => obs s = obs s') (fun _ _ h => h) ?_ (by revert s s'; decide)
    rintro s s' o rfl; revert s s'; decide

end MixedOperationClasses

namespace ProductCarrier

/-- A world, with a fixed first component, and what is known of it.  `true` changes the world by setting its second
component; `false` changes the information. -/
def act : (Bool × Bool) × Bool → Bool → (Bool × Bool) × Bool
  | ((h, _), k), true => ((h, true), k)
  | (w, _), false => (w, true)

def obs (s : (Bool × Bool) × Bool) : Bool := s.1.1 && s.1.2 && s.2

theorem separate_not_joint :
    (∀ s, act (act s true) false = act (act s false) true) ∧
      (∀ b, Fut act obs {b} ((true, false), false) ((false, false), false)) ∧
      ¬ Fut act obs ({true} ∪ {false}) ((true, false), false) ((false, false), false) := by
  refine ⟨by decide, ?_, fun h => absurd (h [true, false] (by simp)) (by decide)⟩
  rintro (_ | _)
  · refine le_fut (fun s s' => s.1.2 = false ∧ s'.1.2 = false) (by decide) ?_ ⟨rfl, rfl⟩
    rintro s s' o rfl; revert s s'; decide
  · refine le_fut (fun s s' => s.2 = false ∧ s'.2 = false) (by decide) ?_ ⟨rfl, rfl⟩
    rintro s s' o rfl; revert s s'; decide

end ProductCarrier

namespace NewReport

/-- The last report, and whether it is shown: `some x` reports `x`, `none` shows the last report from then on. -/
def act (s : Bool × Bool) : Option Bool → Bool × Bool
  | some x => (x, s.2)
  | none => (s.1, true)

def obs (s : Bool × Bool) : Option Bool := if s.2 then some s.1 else none

theorem exchange_not_preserved :
    (∀ s x, act (act s (some x)) none = act (act s none) (some x)) ∧
      (∀ b x y, Fut act obs (Set.range some) (act (act (b, false) (some x)) (some y))
        (act (act (b, false) (some y)) (some x))) ∧
      ¬ Fut act obs Set.univ (act (act (false, false) (some true)) (some false))
        (act (act (false, false) (some false)) (some true)) := by
  refine ⟨by decide, fun b x y => ?_, fun h => absurd (h [none] (by simp)) (by decide)⟩
  refine le_fut (fun s s' => s.2 = false ∧ s'.2 = false) (by decide) ?_ ⟨rfl, rfl⟩
  rintro s s' _ ⟨x, rfl⟩ h
  exact h

end NewReport

end Cascade.Observation.Retention.Examples
