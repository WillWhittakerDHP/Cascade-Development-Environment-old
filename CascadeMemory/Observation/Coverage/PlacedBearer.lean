import CascadeMemory.Observation.Coverage.DetectionLimit

/-!
# A null reading applied to a named bearer

What a null reading excludes is fixed by its field of regard, the points it covers: where the observer stood, which way
they faced and how long they looked.  To exclude it of a named bearer one must know which point that
bearer occupies, and for a face or side of it also how it is turned relative to a supplied frame.  With
a positive detection limit and at least one possible placement, the null settles that the bearer is below the limit exactly
when every possible placement is covered.
-/

set_option autoImplicit false

namespace Cascade.Observation.Coverage
open Cascade.Answer

/-- The situations are pairs of a history and a placement `p`, which with the frame fixes the point `at_ p` observed: `p`
is the bearer's place, or a place with an orientation when the question concerns a side. -/
theorem placed_determined_iff {X V P : Type} [LinearOrder V] [Zero V] {C : Set X} {θ : V} (h0 : 0 < θ) (at_ : P → X)
    {S : Set P} (hS : S.Nonempty) :
    Field.Determined {s : (X → V) × P | s.1 ∈ NotDetected C θ ∧ s.2 ∈ S} (fun s => s.1 (at_ s.2) < θ) True ↔
      ∀ p ∈ S, at_ p ∈ C := by
  classical
  constructor
  · intro h p hp
    by_contra hC
    have := of_eq_true (h.2 (fun x => if x = at_ p then θ else 0, p)
      ⟨fun x hx => by simpa [show x ≠ at_ p from fun e => hC (e ▸ hx)] using h0, hp⟩)
    simp at this
  · obtain ⟨p, hp⟩ := hS
    exact fun h => ⟨⟨(fun _ => 0, p), fun _ _ => h0, hp⟩, fun s hs => eq_true (hs.1 _ (h _ hs.2))⟩

end Cascade.Observation.Coverage
