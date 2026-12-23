import CascadeMemory.Histories.JointReturns.UnavoidableCuts

/-!
# Two fixed local runs synchronizing on one shared event

Part A runs `a s d` through local states `0 1 0 1`; part B runs `b c s` through `0 1 2 1`.
Only `s` is shared. A joint word is admitted when it realizes the two local words (`OrderedCuts.Realizes`), so `s` is
one joint occurrence. The joint state after a prefix is the pair of local states reached (`OrderedCuts.jointState`), and
`ReturnAt` is `UnavoidableCuts.ReturnAt` for these alphabets and local states.

* The admitted words are the three of `admittedWords` (`ReturnGrades.ex1_realizes_iff`);
* through `s` (prefixes of length ≤ 4) the order `a b c s d` has no repeated joint state;
* through `d` every admitted word has a repeated joint state (`certificate`);
* no single pair of positions witnesses the repeat in every word (`no_uniform_positions`), and no single joint state
  does (`ReturnGrades.ex1_not_certainState`).
-/

namespace Cascade.Histories.JointReturns.Examples.TwoPartRun

inductive Ev | a | s | d | b | c
  deriving DecidableEq, Repr

open Ev

def inA : Ev → Bool
  | a | s | d => true
  | _ => false

def inB : Ev → Bool
  | b | c | s => true
  | _ => false

def statesA : List ℕ := [0, 1, 0, 1]
def statesB : List ℕ := [0, 1, 2, 1]

/-- The joint words realizing `a s d` and `b c s`. -/
def admittedWords : List (List Ev) := [[a, b, c, s, d], [b, a, c, s, d], [b, c, a, s, d]]

/-- A repeated joint state at positions `i < j ≤ |w|`. -/
def ReturnAt (w : List Ev) (i j : ℕ) : Prop :=
  UnavoidableCuts.ReturnAt (inA · = true) (inB · = true) (statesA.getD · 0) (statesB.getD · 0) w i j

instance (w : List Ev) (i j : ℕ) : Decidable (ReturnAt w i j) := by
  unfold ReturnAt UnavoidableCuts.ReturnAt; infer_instance

def HasReturnUpTo (w : List Ev) (n : ℕ) : Prop :=
  ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range (n + 1), ReturnAt w i j

instance (w : List Ev) (n : ℕ) : Decidable (HasReturnUpTo w n) := by
  unfold HasReturnUpTo; infer_instance

theorem no_return_through_s : ¬ HasReturnUpTo [a, b, c, s, d] 4 := by decide

theorem local_returns_through_s :
    statesA.getD 0 0 = statesA.getD 2 0 ∧ statesB.getD 1 0 = statesB.getD 3 0 := by decide

theorem no_uniform_positions :
    ¬ ∃ i ∈ Finset.range 6, ∃ j ∈ Finset.range 6, ∀ w ∈ admittedWords, ReturnAt w i j := by
  decide

theorem certificate : ∀ w ∈ admittedWords,
    (w.idxOf a < w.idxOf c ∧ ReturnAt w 2 5) ∨ (w.idxOf b < w.idxOf a ∧ ReturnAt w 1 4) := by
  decide

end Cascade.Histories.JointReturns.Examples.TwoPartRun
