import CascadeMemory.Observation.Coverage.DetectionLimit

/-!
# A null reading whose detection limit is not known

The limit can stand in the question ("was anything there that this test would have shown?") or be supplied with the
observation.  On a scale without a greatest value, a null reading of unknown limit settles the first question and leaves
open whether the quantity is below any positive amount fixed in advance;
once a limit is supplied, `below_limit_determined` settles every bound no finer than it.
-/

set_option autoImplicit false

namespace Cascade.Observation.Coverage
open Cascade.Answer

/-- The situations are pairs of a history and the limit of the test, both unknown.  "Below the test's own limit on `C`"
is settled; "below `v` at `x`" is open for every point `x`, covered or not, and every positive amount `v`. -/
theorem unknown_limit {X V : Type} [LinearOrder V] [Zero V] [NoMaxOrder V] (C : Set X) :
    Field.Determined {p : (X → V) × V | p.1 ∈ NotDetected C p.2} (fun p => ∀ x ∈ C, p.1 x < p.2) True ∧
      ∀ (x : X) (v : V), 0 < v →
        Field.Underdetermined {p : (X → V) × V | p.1 ∈ NotDetected C p.2} (fun p => p.1 x < v) := by
  obtain ⟨θ, hθ⟩ := exists_gt (0 : V)
  refine ⟨⟨⟨(fun _ => 0, θ), fun _ _ => hθ⟩, fun _ hp => eq_true hp⟩, fun x v hv => ?_⟩
  obtain ⟨w, hw⟩ := exists_gt v
  exact ⟨(fun _ => 0, θ), fun _ _ => hθ, (fun _ => v, w), fun _ _ => hw, by simp [hv]⟩

end Cascade.Observation.Coverage
