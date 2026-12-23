import Mathlib

/-!
# Readings as value plus error in an abelian group

Readings indexed by `ι`: `reading v e i = v i + e i` (true value plus occasion error) in an additive
commutative group `G`. A history is a pair `(v, e)`; an admitted family is a set of histories.

* Shifting every value by `c` and every error by `-c` leaves the readings unchanged (`shift_preserves`), so in a family
  closed under this shift the readings determine no target that the shift moves (`shift_odd_not_determined`).  The
  families with `e i₀ = e j` are closed under it (`carryover_shift_closed`).
* Differences of values on occasions with equal errors are determined by the readings (`difference_determined`).  With a
  reference `i₀` of known value whose error equals the subject's, so is the subject's value (`anchored`,
  `anchored_determined`).
* With the reference's own reading as its value, the estimate is the subject reading (`circular`).

Instances, each on two occasions: reference and subject bits with reversals (`CarryOver`, `Bool` under `xor`); a
control of value `0` beside a sample `m`, with backgrounds `b₁`, `b₂` (`Family.Expansion.Examples.Differential`, in
`ℤ`); two dated readings with a joint error law (`ReadingVerdicts.P2`, in `ℝ`).
-/

namespace Cascade.Observation.Calibration.Shift

variable {ι G : Type*} [AddCommGroup G]

def reading (v e : ι → G) : ι → G := fun i => v i + e i

theorem shift_preserves (v e : ι → G) (c : G) :
    Shift.reading (fun i => v i + c) (fun i => e i - c) = Shift.reading v e := by
  funext i; simp [Shift.reading]

theorem shift_odd_not_determined {α : Type*} (A : Set ((ι → G) × (ι → G))) (q : (ι → G) → α) (c : G)
    (hA : ∀ p ∈ A, ((fun i => p.1 i + c), (fun i => p.2 i - c)) ∈ A)
    (p : (ι → G) × (ι → G)) (hp : p ∈ A) (hq : q (fun i => p.1 i + c) ≠ q p.1) :
    ∃ p' ∈ A, Shift.reading p'.1 p'.2 = Shift.reading p.1 p.2 ∧ q p'.1 ≠ q p.1 :=
  ⟨_, hA p hp, shift_preserves p.1 p.2 c, hq⟩

theorem difference_determined (v e v' e' : ι → G) (i j : ι) (he : e i = e j) (he' : e' i = e' j)
    (h : Shift.reading v e = Shift.reading v' e') : v i - v j = v' i - v' j := by
  have hi := congrFun h i; have hj := congrFun h j
  simp only [Shift.reading] at hi hj
  have : v i - v j = (v i + e i) - (v j + e j) := by rw [he]; abel
  have : v' i - v' j = (v' i + e' i) - (v' j + e' j) := by rw [he']; abel
  rw [‹v i - v j = _›, ‹v' i - v' j = _›, hi, hj]

theorem anchored (v e : ι → G) (i₀ j : ι) (z : G) (hz : v i₀ = z) (he : e i₀ = e j) :
    v j = Shift.reading v e j - Shift.reading v e i₀ + z := by
  simp only [Shift.reading]; rw [hz, he]; abel

theorem anchored_determined (v e v' e' : ι → G) (i₀ j : ι) (z : G)
    (hz : v i₀ = z) (hz' : v' i₀ = z) (he : e i₀ = e j) (he' : e' i₀ = e' j)
    (h : Shift.reading v e = Shift.reading v' e') : v j = v' j := by
  rw [anchored v e i₀ j z hz he, anchored v' e' i₀ j z hz' he', h]

theorem carryover_shift_closed (e : ι → G) (i₀ j : ι) (c : G) (he : e i₀ = e j) :
    (fun i => e i - c) i₀ = (fun i => e i - c) j := by simp [he]

theorem circular (v e : ι → G) (i₀ j : ι) :
    Shift.reading v e j - Shift.reading v e i₀ + Shift.reading v e i₀ = Shift.reading v e j := by abel

end Cascade.Observation.Calibration.Shift
