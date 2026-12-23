import CascadeMemory.Settling.Remedies.CoarsestReport
import CascadeMemory.Settling.Remedies.Disturbance

/-!
# A lift with a new test, and destruction in one direction

* A question with no tests is never settled (`original_never`).  Lifting its cases along `π` and adding a test that
  factors through `π` settles it in one reading (`lifted_with_factoring_test_settles`), and so does that test on the
  original cases (`unlifted_test_settles`).
* If reading `x` destroys access to `y` and not conversely, two readings settle parity (`oneWay_settles_two`).
-/

namespace Cascade.Settling.Remedies.Counterexamples

open Remedies
open Settling

/-! ## 1. A factoring new test that comes with a lift -/

/-- The question "which bit?", which is asked with no tests. -/
def R0 (x : Bool) (y : Bool) : Prop := y = x
def t0 : Empty → Bool → Bool := fun e _ => e.elim

theorem original_never (A : Set Empty) (n : ℕ) : ¬ Settleable R0 t0 A n (Set.univ : Set Bool) := by
  rintro ⟨σ, -, hs⟩
  cases σ with
  | done y =>
      have h1 := hs false trivial; have h2 := hs true trivial
      simp [R0] at h1 h2; simp_all
  | ask i _ => exact i.elim

/-- The lift of the cases to pairs, over the first coordinate. -/
def π : Bool × Bool → Bool := Prod.fst
def tL (_ : Unit) (c : Bool × Bool) : Bool := c.1

theorem tL_factors : ∀ c, tL () c = (fun x : Bool => x) (π c) := fun _ => rfl

theorem lifted_with_factoring_test_settles :
    Settleable (fun c y => R0 (π c) y) tL Set.univ 1 (Set.univ : Set (Bool × Bool)) := by
  refine ⟨.ask () (fun o => .done o), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro o ⟨x, h⟩ ⟨-, ho⟩
  simp [tL] at ho; simp [R0, π, ho]

theorem unlifted_test_settles :
    Settleable R0 (fun (_ : Unit) (x : Bool) => x) Set.univ 1 (Set.univ : Set Bool) :=
  (settleable_lift_iff π (fun x => ⟨(x, false), rfl⟩) R0 (fun _ x => x) Set.univ 1 Set.univ).mp
    lifted_with_factoring_test_settles

/-! ## 2. One-way destruction -/

/-- Reading `x` destroys `y`; reading `y` destroys nothing. -/
def D1 (i : Bool) : Set Bool := if i then ∅ else {true}

theorem oneWay_settles_two :
    SettleableD Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t D1 Set.univ 2
      (Set.univ : Set Examples.TwoSwitchParity.Case) := by
  refine ⟨.ask true (fun b => .ask false (fun a => .done (xor a b))), ?_, ?_⟩
  · refine ⟨trivial, fun _ => ⟨by simp [D1], fun _ => trivial⟩⟩
  · rintro b a ⟨x, y⟩ ⟨⟨-, hb⟩, ha⟩
    simp [Examples.TwoSwitchParity.t] at ha hb
    simp [Examples.TwoSwitchParity.R, ha, hb]

end Cascade.Settling.Remedies.Counterexamples
