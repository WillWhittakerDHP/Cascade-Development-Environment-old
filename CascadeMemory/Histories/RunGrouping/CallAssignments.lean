import Cascade.Answer.Field

/-!
# Which call a run answers is not in the times

Dates of calls and runs require only that a run answers no call that did not come before it.
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

/-- An assignment sends each run to the call it answers, or to none.  Every call before the run is open, and so is no
call at all; that the run answers a certain call needs a causal premise or a protocol that excludes the rest. -/
theorem answered_call_field {C R T : Type} [LT T] (call : C → T) (run : R → T) (r : R) :
    Answer.Field {a : R → Option C | ∀ r c, a r = some c → call c < run r} (· r) =
      insert none (some '' {c | call c < run r}) := by
  classical
  ext o
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases h : a r with _ | c
    exacts [.inl h, .inr ⟨c, ha r c h, h.symm⟩]
  · intro ho
    refine ⟨Function.update (fun _ => none) r o, fun r' c h => ?_, by simp⟩
    obtain rfl | hr := eq_or_ne r' r
    · obtain rfl : o = some c := by simpa using h
      simpa using ho
    · simp [hr] at h

end Cascade.Histories.RunGrouping
