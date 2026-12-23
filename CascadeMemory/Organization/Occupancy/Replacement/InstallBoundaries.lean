import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency

open Cascade.Inquiry.ChangeVersusRevision (before lawful present)

/-!
# Grounds about the past, repairs with installations, and gluing of coordinate views

* When a ground about the past is constant on the admitted predecessors of each present state, it
  acts as a fixed ground about the present (`present_ground_fixed`).
* With a role and at least two conditions, future equivalence under words of repairs and
  installations is equality (`repairInstall_future_equiv_iff`).  Under installations alone it is not
  (`Examples.InstallOnly.not_equal_but_equiv`).
* The two coordinate views glue iff the admissible class is the product of its coordinate projections
  (`coordGlue_iff_rectangle`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem present_ground_fixed (τ : W → W → Prop) (A₀ ψ : Set W)
    (hc : ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ))
    (H : Set (W × W)) (hH : H ⊆ lawful τ ∩ before A₀) :
    present (H ∩ before ψ) = present H ∩ {w' | ∀ w ∈ A₀, τ w w' → w ∈ ψ} := by
  ext w'
  constructor
  · rintro ⟨⟨w, w''⟩, ⟨hwH, hwψ⟩, rfl⟩
    refine ⟨⟨_, hwH, rfl⟩, fun v hv htv => ?_⟩
    exact (hc _ w (hH hwH).2 v hv (hH hwH).1 htv).mp hwψ
  · rintro ⟨⟨⟨w, w''⟩, hwH, rfl⟩, hall⟩
    exact ⟨(w, w''), ⟨hwH, hall w (hH hwH).2 (hH hwH).1⟩, rfl⟩

end Cascade.Inquiry.ChangeVersusRevision

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

/-- The alphabet {repair, install}. -/
inductive RIOp (R K V : Type) where
  | rep (k : K) (v : V)
  | ins (r : R) (k : K)

def RIOp.act [DecidableEq R] [DecidableEq K] : RIOp R K V → Config R K V → Config R K V
  | .rep k v, σ => repair k v σ
  | .ins r k, σ => install r k σ

def runRI [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (RIOp R K V)) :
    Config R K V :=
  w.foldl (fun s o => o.act s) σ

theorem repairInstall_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) :
    (∀ w : List (RIOp R K V), roleState (runRI σ w) = roleState (runRI σ' w)) ↔ σ = σ' := by
  constructor
  · intro h
    exact one_step_separates r₀ σ σ' (h []) (fun k v => h [RIOp.rep k v])
      (fun r k => h [RIOp.ins r k])
  · rintro rfl w; rfl

/-- Run installations only. -/
def runInstalls [DecidableEq R] (σ : Config R K V) (w : List (R × K)) : Config R K V :=
  w.foldl (fun s rk => install rk.1 rk.2 s) σ

theorem runInstalls_cond [DecidableEq R] (σ : Config R K V) (w : List (R × K)) :
    (runInstalls σ w).cond = σ.cond := by
  induction w generalizing σ with
  | nil => rfl
  | cons rk w ih => exact ih (install rk.1 rk.2 σ)

namespace Examples.InstallOnly

/-! Configurations of the pump model: `Pump.Cfg` (one role, two pumps, working or not). -/

/-- Pump 0 installed; both pumps failed. -/
def a : Pump.Cfg := ⟨fun _ => 0, fun _ => false⟩
/-- Pump 1 installed; both pumps failed. -/
def b : Pump.Cfg := ⟨fun _ => 1, fun _ => false⟩

theorem not_equal_but_equiv :
    a ≠ b ∧ ∀ w : List (Unit × Fin 2), roleState (runInstalls a w) = roleState (runInstalls b w) := by
  refine ⟨fun h => ?_, fun w => ?_⟩
  · have := congrArg (fun σ : Pump.Cfg => σ.occ ()) h
    simp [a, b] at this
  · funext r
    simp only [roleState, Function.comp_apply, runInstalls_cond]
    rfl

end Examples.InstallOnly

end Cascade.Organization.Occupancy.Replacement

namespace Cascade.Organization.Views

theorem coordGlue_iff_rectangle (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ ∀ g : Fin 2 → Bool, g 0 ∈ coord 0 '' S → g 1 ∈ coord 1 '' S → g ∈ S := by
  rw [coordGlue_iff]
  constructor
  · rintro h g ⟨x, hx, hx0⟩ ⟨y, hy, hy1⟩
    obtain ⟨z, hz, h0, h1⟩ := h x hx y hy
    have : z = g := by
      funext i; fin_cases i
      · simp only [coord] at hx0; exact h0.trans hx0
      · simp only [coord] at hy1; exact h1.trans hy1
    exact this ▸ hz
  · intro h x hx y hy
    refine ⟨![x 0, y 1], h _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩, rfl, rfl⟩

end Cascade.Organization.Views
