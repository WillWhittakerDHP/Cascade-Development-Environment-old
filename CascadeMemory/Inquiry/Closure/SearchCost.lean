import CascadeMemory.Inquiry.Closure.Supplied
import CascadeMemory.Inquiry.Wanted
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Set.Card

/-!
# Open statements on the cost of the relevance closure

`Cascade.Reference.ClosureCost.closureBound` bounds the closure's two searches by an expression that follows its
variable orders.  Three statements are not proved here: a bound by the size of the components of the reduced
constraints (`component_bound`), a cost that includes finding and checking the part and the orders
(`whole_procedure_polytime`), and that the reference search can answer under a state allowance at which the closure
stops (`reference_answers_where_closure_stops`).

Three further questions are open and not stated.  A procedure that, for inputs outside the classes with proved
reductions (separated components with a global guard, amalgamating boundaries, cuts, trees, splits), finds from the
input a view other than the identity view, checks it, keeps a global consistency guard and returns the semantic
verdict: no class of inputs or measure of a view is fixed, and without one evaluating the whole input would meet the
statement.  A procedure that finds a split from the input, with its cost: the split procedure is handed its split.  And
one counter for the tree procedures that includes constructing and checking the tree and the guard as well as
evaluation: they are handed their tree, and only their compatibility evaluations are counted.

For a given split, `Cascade.Form.OpenGlue.SplitCosts.run` counts the construction of the pieces, the licences evaluated
by the guard, and the evaluation, with the bound `run_snd_le`; `Cascade.Form.OpenGlue.CheckCosts` counts the checks of
the declarations in primitive operations.  Neither counts the sets of leaves below the endpoints, the class test on the
endpoints or the sides of the bottom's leaves.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Closure

open Cascade _root_.Inquiry

/-- The operations counted by the closure's searches are at most a fixed power of the size of the reduced problem times
`d ^ (s + 1)`, when no component of the reduced constraints has more than `s` variables and no domain more than `d`
values.  Each search takes an order whose estimated frontier is at most that of an order that lays out the components
one after another, so this is expected to hold; a proof has to follow the hash-based programs that propose the
orders.  It gives nothing within one large component, whatever the width of that component. -/
def component_bound : Wanted := ⟨∃ c : ℕ, ∀ (I : Input) (q : Question) (s d : ℕ),
  I.checkWF = true → I.checkQ q = true →
  let cs := reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)
  (∀ u, {v | Relation.ReflTransGen (Shares cs) u v}.encard ≤ s) → (∀ u ∈ varsOf I cs, (I.gdom u).length ≤ d) →
  (closureRunW I q none none).2 ≤ ((varsOf I cs).length + (cs.map G.size).sum + 1) ^ c * d ^ (s + 1)⟩

/-- A ground variable as a list of numbers. -/
def gvCode : GV → List ℕ
  | .ref d => [0, d]
  | .ex b => [1, b]
  | .val a b => [2, a, b]
  | .ans => [3]
  | .aux k => [4, k]

/-- A ground formula as a list of numbers, in prefix form. -/
def gCode : G → List ℕ
  | .tt => [0]
  | .ff => [1]
  | .not g => 2 :: gCode g
  | .and g h => 3 :: (gCode g ++ gCode h)
  | .or g h => 4 :: (gCode g ++ gCode h)
  | .inSet v ks => 5 :: (gvCode v ++ ks.length :: ks)
  | .bit v => 6 :: gvCode v

/-- Ground constraints, the domain of each declared reference variable, and a counted-work allowance. -/
structure GroundInstance where
  cs : List G
  refDoms : List (List ℕ)
  work : ℕ

/-- The instance as a word, numbers in unary. -/
def GroundInstance.bits (x : GroundInstance) : List Bool :=
  (x.work :: x.cs.length :: (x.cs.flatMap gCode ++ x.refDoms.flatMap fun l => l.length :: l)).flatMap
    fun n => List.replicate n true ++ [false]

/-- The domains of the ground variables, as in `Cascade.Supplied.gdom`. -/
def GroundInstance.dom (x : GroundInstance) : GV → List ℕ
  | .ref d => x.refDoms.getD d [0]
  | .ans => [0, 1, 2]
  | _ => [0, 1]

/-- On ground constraints, the whole closure under a counted-work allowance written in unary runs in polynomial time:
fixing the apparent couplings, finding and checking the part, ordering, and both searches, the guard included.  So the
total cost would be polynomial in the ground problem and the operations that `closureRunW` counts.  Grounding is not
included. -/
def whole_procedure_polytime : Wanted := ⟨∀ v : Verdict, Nonempty (Turing.TM2ComputableInPolyTime
  GroundInstance.bits (fun b => [b]) fun x =>
    decide ((groundRunW x.cs ((List.range x.refDoms.length).map .ref) x.dom none (some x.work)).1 = .verdict v))⟩

/-- Under some state allowance the reference search returns a verdict where the closure stops, so equal allowances do
not favour the closure uniformly.  `stopped` with three states is a witness by compiled evaluation; the searches use
hash tables that the kernel does not evaluate, so it is no proof. -/
def reference_answers_where_closure_stops : Wanted := ⟨∃ (I : Input) (q : Question) (b k i : ℕ) (v : Verdict),
  I.org.H.acyclicCheck = true ∧ Reference.run I (.polar q) (some b) = .verdict v ∧
    closureRun I q (some b) = .exhausted k i⟩

/-- Three descriptions with two constraints, the second of which holds in no world. -/
def stopped : Input :=
  ⟨3, [[some 0, some 1, some 2], [some 1, some 2, none], [some 0, some 1, some 2]],
    ⟨0, ⟨(·.elim0), (·.elim0), []⟩, (·.elim0)⟩, [], [],
    [.or (.attrIs 0 (.d 1) true) (.not (.coref (.d 2) (.d 0))),
      .or (.refIs (.d 1) 0) (.not (.coref (.d 0) (.d 0)))], []⟩

#guard Reference.run stopped (.polar ⟨.tt, .coref (.d 2) (.d 2)⟩) (some 3) == .verdict .noAdmissible
#guard closureRun stopped ⟨.tt, .coref (.d 2) (.d 2)⟩ (some 3) == .exhausted 3 2

end Cascade.Inquiry.Closure
