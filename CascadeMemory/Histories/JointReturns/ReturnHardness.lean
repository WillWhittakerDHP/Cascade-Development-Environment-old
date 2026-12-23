import CascadeMemory.Histories.JointReturns.UnavoidableCuts
import CascadeMemory.Settling.Obstructions.MonotoneHardness

/-!
# How hard is it to decide that a joint return is certain?

For finite words every grade of a joint return is decidable by listing the joint words (`realizes_iff_mem_merges`),
of which there may be exponentially many.  A joint word without a return is a certificate, of polynomial size, that a
return is not certain, so that certain return lies in coNP.  Two questions are open: whether it is coNP-hard when
the words may have any number of shared occurrences (`certainReturn_hard`), and whether it is decidable in polynomial
time for each bound on that number (`certainReturn_fewShared`).

A joint word is fixed by the order of the private occurrences of the two parts within each block between shared
occurrences.  So certain return always amounts to a finite disjunction of conjunctions of such order relations, one
conjunction for each joint word and place of return, that holds of every joint word.  How short such a disjunction
can be is open too; a short one easy to check for every pair of words would put certain return in NP.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open Settling.Obstructions (unary CoverReduces)

/-- Two alphabets, a word over each, and the states of each part after its successive letters, all as lists of
numbers.  A state not listed is `0`. -/
structure ReturnInstance where
  (alphA alphB u v statesA statesB : List ℕ)

/-- The six lists, numbers in unary, each number marked and each list closed. -/
def ReturnInstance.bits (I : ReturnInstance) : List Bool :=
  [I.alphA, I.alphB, I.u, I.v, I.statesA, I.statesB].flatMap fun l =>
    l.flatMap (fun n => true :: unary n) ++ [false]

/-- A return is certain for the instance. -/
def ReturnInstance.Certain (I : ReturnInstance) : Prop :=
  CertainReturn (· ∈ I.alphA) (· ∈ I.alphB) I.u I.v (I.statesA.getD · 0) (I.statesB.getD · 0)

/-- Deciding whether a joint return is certain is coNP-hard: set cover reduces to its negation. -/
def certainReturn_hard : Wanted := ⟨CoverReduces ReturnInstance.bits fun I => ¬ I.Certain⟩

/-- For each `n`, some function computable in polynomial time decides whether a joint return is certain, for words with
at most `n` shared occurrences. -/
def certainReturn_fewShared : Wanted := ⟨∀ n : ℕ, ∃ f : ReturnInstance → Bool,
  Nonempty (Turing.TM2ComputableInPolyTime ReturnInstance.bits (fun b => [b]) f) ∧
    ∀ I, (proj (fun a => a ∈ I.alphA ∧ a ∈ I.alphB) I.u).length ≤ n → (f I = true ↔ I.Certain)⟩

end Cascade.Histories.JointReturns.UnavoidableCuts
