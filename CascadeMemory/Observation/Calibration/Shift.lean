import Mathlib

/-!
# The shift reading in an abelian group

Readings indexed by `ι`: `reading v e i = v i + e i` (true value plus occasion error) in an additive
commutative group `G`. A history is a pair `(v, e)`; an admitted family is a set of histories.

Instances, each on two occasions: reference and subject bits with reversals (`CarryOver`, `Bool` under `xor`); a control of
value `0` beside a sample `m`, with backgrounds `b₁`, `b₂` (`Family.Expansion.Examples.Differential`, in `ℤ`); two dated
readings with a joint error law (`ReadingVerdicts.P2`, in `ℝ`).
-/

namespace Cascade.Observation.Calibration.Shift

variable {ι G : Type*} [AddCommGroup G]

def reading (v e : ι → G) : ι → G := fun i => v i + e i

/-- Shifting every value by `c` and every error by `-c` leaves every reading unchanged. -/
theorem shift_preserves (v e : ι → G) (c : G) :
    Shift.reading (fun i => v i + c) (fun i => e i - c) = Shift.reading v e := by
  funext i; simp [Shift.reading]

/-- If the admitted family is closed under the common shift by `c`, no target that the shift moves is
determined by the readings. -/
theorem shift_odd_not_determined {α : Type*} (A : Set ((ι → G) × (ι → G))) (q : (ι → G) → α) (c : G)
    (hA : ∀ p ∈ A, ((fun i => p.1 i + c), (fun i => p.2 i - c)) ∈ A)
    (p : (ι → G) × (ι → G)) (hp : p ∈ A) (hq : q (fun i => p.1 i + c) ≠ q p.1) :
    ∃ p' ∈ A, Shift.reading p'.1 p'.2 = Shift.reading p.1 p.2 ∧ q p'.1 ≠ q p.1 :=
  ⟨_, hA p hp, shift_preserves p.1 p.2 c, hq⟩

/-- Differences of values on occasions with equal errors are determined by the readings. -/
theorem difference_determined (v e v' e' : ι → G) (i j : ι) (he : e i = e j) (he' : e' i = e' j)
    (h : Shift.reading v e = Shift.reading v' e') : v i - v j = v' i - v' j := by
  have hi := congrFun h i; have hj := congrFun h j
  simp only [Shift.reading] at hi hj
  have : v i - v j = (v i + e i) - (v j + e j) := by rw [he]; abel
  have : v' i - v' j = (v' i + e' i) - (v' j + e' j) := by rw [he']; abel
  rw [‹v i - v j = _›, ‹v' i - v' j = _›, hi, hj]

/-- Anchoring: a reference `i₀` of independently known value `z` whose error equals the subject's
determines the subject's value: `v j = reading j - reading i₀ + z`. -/
theorem anchored (v e : ι → G) (i₀ j : ι) (z : G) (hz : v i₀ = z) (he : e i₀ = e j) :
    v j = Shift.reading v e j - Shift.reading v e i₀ + z := by
  simp only [Shift.reading]; rw [hz, he]; abel

/-- Hence two admitted histories with the same readings, the reference fixed at `z` and the
carry-over premise, agree on the subject.  Both premises are supplied, the value by the reference's own certification.  A
common shift keeps the carry-over premise (`carryover_shift_closed`) and moves `v i₀`, so by `shift_preserves` the readings
do not test `z`, which chooses among the shifted accounts.  They do not establish carry-over either, since suitable errors
give any readings (`Shift.exists_errors`).  With both premises the reference shows the subject's error,
`reading i₀ - z`; this is what entitles a real reference sample to stand for a reading of the instrument's behaviour. -/
theorem anchored_determined (v e v' e' : ι → G) (i₀ j : ι) (z : G)
    (hz : v i₀ = z) (hz' : v' i₀ = z) (he : e i₀ = e j) (he' : e' i₀ = e' j)
    (h : Shift.reading v e = Shift.reading v' e') : v j = v' j := by
  rw [anchored v e i₀ j z hz he, anchored v' e' i₀ j z hz' he', h]

/-- Without the known value, the shift moves the subject: the family of histories with carry-over
`e i₀ = e j` is closed under every common shift. -/
theorem carryover_shift_closed (e : ι → G) (i₀ j : ι) (c : G) (he : e i₀ = e j) :
    (fun i => e i - c) i₀ = (fun i => e i - c) j := by simp [he]

/-- Circular certification: taking the reference value from its own reading under the presumption of
zero error (`z := reading i₀`) yields the estimate `reading j`, i.e. the raw subject reading. -/
theorem circular (v e : ι → G) (i₀ j : ι) :
    Shift.reading v e j - Shift.reading v e i₀ + Shift.reading v e i₀ = Shift.reading v e j := by abel

end Cascade.Observation.Calibration.Shift
