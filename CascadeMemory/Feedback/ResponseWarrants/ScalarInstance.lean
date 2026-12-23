import Mathlib
import CascadeMemory.Feedback.ResponseWarrants.Basic
import CascadeMemory.Feedback.ResponseWarrants.RelationalLoops
import CascadeMemory.Feedback.Balance.Scalar

open Cascade.Feedback.Balance.Scalar.Fibre (Balance U k)

/-!
# The scalar feedback fibre theorem as an instance of the drive-separating parametrization

* In balance coordinates `s` the scalar laws are *not* drive-separating: a balance need not
  determine its drive (`balance_not_driveSeparating`, `t` constant).
* They are drive-separating on the *whole state* `(e, s)` constrained by the drive-free
  constitutive law `p s = t e` (`State`), where the drive is read by `driveMap`, `(e, s) ↦ e + h s`.  The states at
  drive `u` are the balances at `u` (`balanceEquiv`), so `balance_all_iff` applies.  The coordinate `e` identifies the
  state space with `ℝ` (`stateEquiv`) and turns the drive map into `U` (`W_eq`), which gives the criteria
  `Cascade.Feedback.Balance.Scalar.Fibre.{exists_iff_surjective, atMostOne_iff_injective, existsUnique_iff_bijective}`.
* Under drive uncertainty, constancy on `DriveB` is *necessary and sufficient* for a common
  answer across the epistemically possible responses; `Settles` at the actual drive needs
  neither.
* Given a realized response that the model admits, `Determines` alone settles.
-/

namespace Cascade.Feedback.ResponseWarrants.ScalarInstance

open ResponseWarrants Function

noncomputable section

variable (p : ℝ ≃ ℝ) (t : ℝ → ℝ) (h : ℝ)

/-! ## 1. Balance coordinates are not drive-separating -/

/-- With `p = id`, `t ≡ 0`, `h = 1`, the balance `s = 0` is admitted at every drive, so no
`W : ℝ → ℝ` has `Balance u s ↔ W s = u`. -/
theorem balance_not_driveSeparating :
    ¬ ∃ W : ℝ → ℝ, ∀ u s, Balance (Equiv.refl ℝ) (fun _ => 0) 1 u s ↔ W s = u := by
  rintro ⟨W, hW⟩
  have h0 : W 0 = 0 := (hW 0 0).1 (by simp [Balance])
  have h1 : W 0 = 1 := (hW 1 0).1 (by simp [Balance])
  rw [h0] at h1; exact zero_ne_one h1

/-! ## 2. The whole-state instance -/

/-- Whole response: error `e` and balance variable `s`, obeying the drive-free law `p s = t e`. -/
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

/-! ## 3. Drive uncertainty: what is necessary and sufficient -/

/-- An inquirer who knows only `u0 ∈ D` and that some response occurs can name the answer iff
`π` is constant on `DriveB R D`: the condition is exact, not merely sufficient. -/
theorem commonAnswer_iff_robustDetermines {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans}
    {D : Set U'} (hne : (DriveB R D).Nonempty) :
    (∃ c, ∀ x ∈ DriveB R D, π x = c) ↔ RobustDetermines R π D := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy; rw [hc x hx, hc y hy]
  · intro hd
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨π x0, fun x hx => hd x hx x0 hx0⟩

/-- Failure of robust determinacy exhibits two epistemically possible responses (under drives
in `D`) with different answers. -/
theorem not_robust_witness {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {D : Set U'}
    (h : ¬ RobustDetermines R π D) :
    ∃ u1 ∈ D, ∃ u2 ∈ D, ∃ x1 ∈ B R u1, ∃ x2 ∈ B R u2, π x1 ≠ π x2 := by
  simp only [RobustDetermines, mem_DriveB, not_forall] at h
  obtain ⟨x1, ⟨u1, hu1, hx1⟩, x2, ⟨u2, hu2, hx2⟩, hne⟩ := h
  exact ⟨u1, hu1, u2, hu2, x1, hx1, x2, hx2, hne⟩

/-! ## 4. Realized versus admitted response -/

/-- If the realized response `x0` is admitted by the model (soundness), determinacy alone
settles the question and fixes its value; model existence adds nothing. -/
theorem settles_of_realized {U' A Ans : Type*} {R : U' → A → Prop} {π : A → Ans} {u : U'}
    {x0 : A} (hsound : x0 ∈ B R u) (hd : Determines R π u) :
    Settles R π u ∧ ∀ x ∈ B R u, π x = π x0 :=
  ⟨⟨⟨x0, hsound⟩, hd⟩, fun x hx => hd x hx x0 hsound⟩

/-- Determinacy passes to any sub-family (the realized responses, if the model over-admits);
existence does not: the model may admit responses the system never shows. -/
theorem determines_mono {U' A Ans : Type*} {R R' : U' → A → Prop} {π : A → Ans} {u : U'}
    (hsub : B R' u ⊆ B R u) (hd : Determines R π u) : Determines R' π u :=
  fun x hx y hy => hd x (hsub hx) y (hsub hy)

end Cascade.Feedback.ResponseWarrants.ScalarInstance
