import Mathlib
import CascadeMemory.Inquiry.DisturbingTests.DisturbingSteps

open Cascade.Inquiry.DisturbingTests.DisturbingSteps (Determined before diag run undisturbed)
open Cascade.Inquiry.DisturbingTests.DisturbingSteps.Examples.Panel (PX cool cool_iterate_fst feel_state pT pr)

/-!
# A counterfactual settled by a test that leaves the original open

`DisturbingSteps.Examples.Panel.feel_cooling` uses `cool (t, d) = (false, d)`: the undisturbed temperature
at `n ≥ 1` is `false` for every original, so it is settled before any test
(`cool_settled_from_diag`). Here `equil (t, d) = (d, d)` (a closed panel equilibrates with its
draft): the undisturbed temperature at `n ≥ 1` is open at the start (`equil_open_from_diag`),
settled after `feel`, while the earlier temperature stays open (`feel_equil`).
-/

namespace Cascade.Inquiry.DisturbingTests.DisturbingSteps.Examples.CoolingCounterfactual

/-- Equilibration with the draft. -/
def equil : PX → PX
  | (_, d) => (d, d)

theorem equil_iterate (n : ℕ) (x : PX) : equil^[n + 1] x = (x.2, x.2) := by
  induction n with
  | zero => obtain ⟨t, d⟩ := x; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

theorem cool_settled_from_diag (n : ℕ) :
    Determined (diag : Set (PX × PX)) (undisturbed Prod.fst cool (n + 1)) := by
  intro p _ q _
  simp only [undisturbed, cool_iterate_fst]

/-- With equilibration, the undisturbed temperature is open before any test. -/
theorem equil_open_from_diag (n : ℕ) :
    ¬ Determined (diag : Set (PX × PX)) (undisturbed Prod.fst equil (n + 1)) := by
  intro h
  have := h ((true, true), (true, true)) rfl ((true, false), (true, false)) rfl
  simp [undisturbed, equil_iterate] at this

/-- After `feel`, the earlier temperature is open while the undisturbed temperature at every
horizon `n ≥ 1` is settled — and that target was open beforehand. -/
theorem feel_equil :
    ¬ Determined (run pr pT [(.feel, true)] diag) (before Prod.fst) ∧
      ∀ n, Determined (run pr pT [(.feel, true)] diag) (undisturbed Prod.fst equil (n + 1)) := by
  refine ⟨fun h => ?_, fun n => ?_⟩
  · have := h ((true, true), (true, true)) ((feel_state _ _ _).2 ⟨rfl, rfl⟩)
      ((false, true), (true, true)) ((feel_state _ _ _).2 ⟨rfl, rfl⟩)
    simp [before] at this
  · rintro ⟨a, x⟩ ha ⟨b, x'⟩ hb
    rw [feel_state] at ha hb
    simp [undisturbed, equil_iterate, ha.1, hb.1]

end Cascade.Inquiry.DisturbingTests.DisturbingSteps.Examples.CoolingCounterfactual
