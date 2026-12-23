import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Inquiry.Menus.Examples.FaultLog

/-!
# Choosing before a step or at it

A part that makes an internal choice at a step has exactly the failures of the parts that made the choice before it, if
the options enable the same labels at that step (`failures_eq_iUnion`).  So no observer of records and refusals tells an
early from a late choice.  Neither does a test asking that every completed run succeed: where runs are bounded, a run
that stops short of success ends in a failure.

What the choice can guarantee does differ, with the order of the quantifiers (`Examples.ArmedPair.early_late`), but only
an agent who controls the choice can use the late one.  If a further port reads the choice before the step, the late
chooser has to commit early and the two are one.  If it reads the choice afterwards the theorem still applies, with the
choice kept in the later presents.  Telling them apart needs a controlled choice, or probabilities.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Runs

/-- `l` chooses at its first step among the options `i`, and `e i` has already chosen `i`. -/
theorem failures_eq_iUnion {X L ι : Type} [Nonempty ι] {S : LTS X L} {l : X} {e : ι → X}
    (hl : ∀ a y, S.step l a y ↔ ∃ i, S.step (e i) a y)
    (he : ∀ i j a y, S.step (e i) a y → ∃ y', S.step (e j) a y') : Failures S l = ⋃ i, Failures S (e i) := by
  ext ⟨w, R⟩
  simp only [Failures, Set.mem_ofPred_eq, Set.mem_iUnion]
  cases w with
  | nil =>
    simp only [Run.nil_iff, exists_eq_left', Refuses, hl]
    refine ⟨fun h => ⟨Classical.arbitrary ι, fun a ha y hs => h a ha y ⟨_, hs⟩⟩, ?_⟩
    rintro ⟨i, h⟩ a ha y ⟨j, hs⟩
    obtain ⟨y', hs'⟩ := he j i a y hs
    exact h a ha y' hs'
  | cons a w => simp only [Run.cons_iff, hl]; grind

namespace Examples.ArmedPair

open Inquiry.Menus.Examples.FaultLog (Fault replS)

/-- `committed r`: the pair of faults other than `r` is armed.  `late`: no pair is armed yet.  `asked q r`: `q` was
requested and the pair without `r` is armed.  `answered r`: the response was given. -/
inductive Cond
  | committed (r : Fault) | late | asked (q r : Fault) | answered (r : Fault) | done

/-- The response is `true` for a reading of the requested channel and `false` for "unavailable", which uses the reading
too.  `pair r` is a port that reads the armed pair after the response. -/
inductive Label
  | request (q : Fault) | response (available : Bool) | pair (r : Fault)

inductive Step : Cond → Label → Cond → Prop
  | early (q r) : Step (.committed r) (.request q) (.asked q r)
  | late (q r) : Step .late (.request q) (.asked q r)
  | respond (q r) (b : Bool) (h : b = true ↔ q ∈ replS r) : Step (.asked q r) (.response b) (.answered r)
  | read (r) : Step (.answered r) (.pair r) .done

/-- Equal failures; no pair chosen early serves every request; for every request some pair serves it. -/
theorem early_late :
    Failures ⟨Step⟩ .late = ⋃ r, Failures ⟨Step⟩ (.committed r) ∧
      (¬ ∃ r, ∀ q, q ∈ replS r) ∧ ∀ q, ∃ r, q ∈ replS r := by
  have : Nonempty Fault := ⟨.A⟩
  refine ⟨failures_eq_iUnion (fun a y => ⟨?_, ?_⟩) ?_, fun ⟨r, h⟩ => h r rfl, fun q => ?_⟩
  · rintro ⟨⟩; exact ⟨_, .early _ _⟩
  · rintro ⟨r, ⟨⟩⟩; exact .late _ _
  · rintro i j _ _ ⟨⟩; exact ⟨_, .early _ _⟩
  · cases q
    exacts [⟨.B, by simp [replS]⟩, ⟨.A, by simp [replS]⟩, ⟨.A, by simp [replS]⟩]

end Examples.ArmedPair

end Cascade.Histories.Equivalence
