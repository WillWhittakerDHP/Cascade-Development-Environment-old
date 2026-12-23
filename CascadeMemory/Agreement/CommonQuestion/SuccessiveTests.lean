import CascadeMemory.Choice.Transversal.Redescription

/-!
# Tests in succession

When a succession of tests counts as one inquiry and two components are run under the same procedure, replacing
one component by the other is compared by the partitions of the cases that their records induce, succession by
succession.  Agreement on every single test from a fresh start does not give agreement on successions without
reset: the first test may change what a component retains.
-/

set_option autoImplicit false

namespace Cascade.Agreement.CommonQuestion

open Choice.Transversal.Redescription

/-- Two components with the readings `rEx`: a test may reset the first (`eEx`) and never changes the second. -/
theorem single_tests_agree_succession_differs :
    (∀ i, readSeq rEx eEx [i] = readSeq rEx (fun _ s => s) [i]) ∧
      Setoid.ker (readSeq rEx eEx [true, false]) ≠ Setoid.ker (readSeq rEx (fun _ s => s) [true, false]) := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have := (Setoid.ext_iff.1 h true false).1 (by simp [readSeq, rEx, eEx])
  simp [readSeq, rEx] at this

end Cascade.Agreement.CommonQuestion
