import Mathlib
import CascadeMemory.Feedback.ResponseWarrants.Basic
import CascadeMemory.Feedback.ResponseWarrants.RelationalLoops
import CascadeMemory.Feedback.Balance.Scalar

open Cascade.Feedback.Balance.Scalar.Fibre (Balance U k)

/-!
# The scalar feedback loop as a drive map on its states

* In the balance coordinate `s` a balance need not determine its drive (`balance_not_driveSeparating`, `t` constant).
* On the states `(e, s)` with `p s = t e` (`State`) the drive is read by `driveMap`, `(e, s) ↦ e + h s`, and the states
  at drive `u` are the balances at `u` (`balanceEquiv`).  The coordinate `e` identifies the state space with `ℝ`
  (`stateEquiv`) and turns the drive map into `U` (`W_eq`).
* When some drive in `D` admits a response, the responses in `DriveB R D` have a common answer iff the question is
  robustly determined over `D` (`commonAnswer_iff_robustDetermines`).
* Given one admitted response, `Determines` gives `Settles` (`settles_of_realized`), and determinacy passes to any
  sub-family (`determines_mono`).
-/

namespace Cascade.Feedback.ResponseWarrants.ScalarInstance

open ResponseWarrants Function

noncomputable section

variable (p : ℝ ≃ ℝ) (t : ℝ → ℝ) (h : ℝ)

/-! ## 1. Balance coordinates are not drive-separating -/

theorem balance_not_driveSeparating :
    ¬ ∃ W : ℝ → ℝ, ∀ u s, Balance (Equiv.refl ℝ) (fun _ => 0) 1 u s ↔ W s = u := by
  rintro ⟨W, hW⟩
  have h0 : W 0 = 0 := (hW 0 0).1 (by simp [Balance])
  have h1 : W 0 = 1 := (hW 1 0).1 (by simp [Balance])
  rw [h0] at h1; exact zero_ne_one h1

/-! ## 2. The whole-state instance -/

/-- The states: error `e` and balance variable `s` with the drive-free law `p s = t e`. -/
def State : Set (ℝ × ℝ) := {x | p x.2 = t x.1}

/-- The state space is the graph of `k`, parametrized by the error coordinate. -/
def stateEquiv : State p t ≃ ℝ where
  toFun x := x.1.1
  invFun e := ⟨(e, k p t e), by simp [k, State]⟩
  left_inv x := by
    obtain ⟨⟨e, s⟩, hx⟩ := x
    have hx' : p s = t e := hx
    apply Subtype.ext
    simp only [k, ← hx', Equiv.symm_apply_apply]
  right_inv e := rfl

theorem W_eq : driveMap (State p t) (h * ·) = U p t h ∘ stateEquiv p t := by
  funext x
  obtain ⟨⟨e, s⟩, hx⟩ := x
  have hx' : p s = t e := hx
  show e + h * s = e + h * p.symm (t e)
  rw [← hx', Equiv.symm_apply_apply]

end

/-! ## 3. Drive uncertainty -/

theorem commonAnswer_iff_robustDetermines {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans}
    {D : Set U'} (hne : (DriveB R D).Nonempty) :
    (∃ c, ∀ x ∈ DriveB R D, π x = c) ↔ RobustDetermines R π D := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy; rw [hc x hx, hc y hy]
  · intro hd
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨π x0, fun x hx => hd x hx x0 hx0⟩

theorem not_robust_witness {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {D : Set U'}
    (h : ¬ RobustDetermines R π D) :
    ∃ u1 ∈ D, ∃ u2 ∈ D, ∃ x1 ∈ B R u1, ∃ x2 ∈ B R u2, π x1 ≠ π x2 := by
  simp only [RobustDetermines, mem_DriveB, not_forall] at h
  obtain ⟨x1, ⟨u1, hu1, hx1⟩, x2, ⟨u2, hu2, hx2⟩, hne⟩ := h
  exact ⟨u1, hu1, u2, hu2, x1, hx1, x2, hx2, hne⟩

/-! ## 4. Realized versus admitted response -/

theorem settles_of_realized {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {u : U'}
    {x0 : A} (hsound : x0 ∈ B R u) (hd : Determines R π u) :
    Settles R π u ∧ ∀ x ∈ B R u, π x = π x0 :=
  ⟨⟨⟨x0, hsound⟩, hd⟩, fun x hx => hd x hx x0 hsound⟩

theorem determines_mono {U' A Ans : Type*} {R R' : U' → A → Prop} {π : A → Ans} {u : U'}
    (hsub : B R' u ⊆ B R u) (hd : Determines R π u) : Determines R' π u :=
  fun x hx y hy => hd x (hsub hx) y (hsub hy)

end Cascade.Feedback.ResponseWarrants.ScalarInstance
