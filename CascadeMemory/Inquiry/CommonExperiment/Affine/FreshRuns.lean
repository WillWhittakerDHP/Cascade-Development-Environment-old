import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import Mathlib

/-!
# Separation by several fresh runs

Beside a preset course (`AvoidsPreset`) and one plan that responds to readings (`Avoids`), an experiment
may consist of several runs, each with its own plan.  The question is then a covering one: divide
the obstructions into classes, one for each run, that a single plan avoids.  Choosing a later plan from
the record of an earlier run can save any number of runs.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y ι : Type} {n : ℕ} {S : Set ℝ}

/-- Runs `j : J`, their plans fixed in advance, such that each obstruction is avoided in at least one run.
If the hidden condition may differ from run to run, `ι` indexes the pairs of rival laws. If every run starts
from the same hidden condition, it indexes the pairs together with a condition for each of the two laws,
which only makes the obstructions smaller. -/
def AvoidsInRuns (J : Type) (S : Set ℝ) (P : ι → Hist Y n → Prop) : Prop :=
  ∃ p : J → Plan Y S n, ∀ i, ∃ j, ∀ r, Follows n (p j) r → ¬ P i r

/-- So as many runs as obstructions suffice if each is avoidable, and one run is one plan for the union. -/
theorem avoidsInRuns_iff {J : Type} {P : ι → Hist Y n → Prop} :
    AvoidsInRuns J S P ↔ ∃ f : ι → J, ∀ j, Avoids S fun r => ∃ i, f i = j ∧ P i r := by
  constructor
  · rintro ⟨p, hp⟩
    choose f hf using hp
    exact ⟨f, fun j => ⟨p j, fun r hr ⟨i, e, hi⟩ => hf i r (e ▸ hr) hi⟩⟩
  · rintro ⟨f, hf⟩
    choose p hp using hf
    exact ⟨p, fun i => ⟨f i, fun r hr hi => hp _ r hr ⟨i, rfl, hi⟩⟩⟩

/-- Obstruction `i` replies `a i` to every command but `a i`. Plans fixed in advance need a run for each
obstruction; two runs suffice if the second plan `q r` may depend on the record `r` of the first. -/
theorem later_plan_from_earlier_record {a : ι → ℝ} (ha : Function.Injective a) :
    let P : ι → Hist ℝ 1 → Prop := fun i (r : ℝ × ℝ × ℝ) => r.2.2 = a i ∧ r.2.1 ≠ a i
    (∀ J, AvoidsInRuns J Set.univ P → Nonempty (ι ↪ J)) ∧
      ∃ (p : Plan ℝ Set.univ 1) (q : Hist ℝ 1 → Plan ℝ Set.univ 1),
        ∀ i r s, Follows 1 p r → P i r → Follows 1 (q r) s → ¬ P i s := by
  refine ⟨fun J ⟨p, hp⟩ => ?_, ((), fun _ => ⟨0, trivial⟩),
    fun r : ℝ × ℝ × ℝ => ((), fun _ => ⟨r.2.2, trivial⟩), ?_⟩
  · choose f hf using hp
    have key (i) : ((p (f i)).2 (0 : ℝ)).1 = a i := by
      by_contra h
      exact hf i ((0 : ℝ), _, a i) ⟨trivial, rfl⟩ ⟨rfl, h⟩
    exact ⟨f, fun i k e => ha (by rw [← key i, ← key k, e])⟩
  · rintro i r s - ⟨hr, -⟩ ⟨-, hs⟩ ⟨-, h⟩
    exact h (hs.trans hr)

end Cascade.Inquiry.CommonExperiment.Affine
