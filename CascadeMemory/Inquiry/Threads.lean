import Cascade.Observation

/-!
# How a line of inquiry ends

A line of inquiry ends resolved, handed on or bounded, or it just stops.  Only the first answers its question; the other
three are statements about the inquiry.
-/

set_option autoImplicit false

namespace Cascade.Inquiry

/-- The end of a line of inquiry whose question has answers in `A`; `N` holds notes.  Only `resolved` says something
about the subject.  A `bounded` inquiry records what blocks it, why, which expectations run into the block and what
would resolve them; a `stopped` one records none of that, and its question is open. -/
inductive Ending (A N : Type*)
  | resolved (answer : A)
  | handedOn (successor : N)
  | bounded (block reason : N) (expectations wouldResolve : List N)
  | stopped

/-- What an ending says about the subject. -/
def Ending.answer? {A N : Type*} : Ending A N → Option A
  | .resolved a => some a
  | _ => none

/-- A line of inquiry into `question`: the explanations still live, the tests on record, and how it ended. -/
structure Thread (M T V A N : Type) where
  question : M → A
  live : Set M
  tests : Set T
  outcome : T → M → V
  ending : Ending A N

/-- The thread still names a live explanation, and the tests on record would together discriminate between any two live
explanations that answer the question differently. -/
def Thread.Resumable {M T V A N : Type} (t : Thread M T V A N) : Prop :=
  t.live.Nonempty ∧ Observation.Resolves t.live (fun m (i : t.tests) => t.outcome i m) t.question

end Cascade.Inquiry
