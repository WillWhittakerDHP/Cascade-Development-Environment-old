import CascadeMemory.Withdrawal.Records.Revision
import CascadeMemory.Inquiry.Wanted

/-!
# When correcting any past step needs a growing record

The least record that answers every correction of a history of steps is the table of those answers
(`Cascade.Observation.Retention.view_coarsest`), so what it costs is the number of such tables.  If the step to be
corrected is known in advance, a bounded record suffices (`fixedRecord_suffices`).  If any step may be named, whether the
number of tables grows with the length is asked here for any finite set of states.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

variable {Q A : Type}

/-- The answers `g` to replacing each step in turn by each operation of `ops`. -/
def correctionTable (ops : Set (Q → Q)) (g : Q → A) (q : Q) (h : List (Q → Q)) : List (ops → A) :=
  (List.range h.length).map fun k r => g (run (h.set k r) q)

/-- For finitely many states, the number of correction tables of histories of length `n` is unbounded in `n` exactly
when some history can be lengthened by repeating `u` before `y` or `v` after it, two loops of one length that change
neither the state before a later step nor the answers after an earlier one, and the two ways give different tables.
Steps that filter are included: a partial map is a map on states with one more, the failed one, and a step on relations
between originals and present conditions is a map on the set of such relations. -/
def correctionTables_unbounded_iff : Cascade.Wanted := ⟨
  ∀ (Q A : Type) [Finite Q] (ops : Set (Q → Q)) (g : Q → A) (q : Q),
    (¬ ∃ b, ∀ n, (correctionTable ops g q '' {h | h.length = n ∧ ∀ f ∈ h, f ∈ ops}).ncard ≤ b) ↔
      ∃ x u y v z : List (Q → Q), (∀ f ∈ x ++ u ++ y ++ v ++ z, f ∈ ops) ∧ u.length = v.length ∧
        run (x ++ u) q = run x q ∧ run (x ++ y ++ v) q = run (x ++ y) q ∧
        g ∘ run (u ++ y ++ z) = g ∘ run (y ++ z) ∧ g ∘ run (v ++ z) = g ∘ run z ∧
        correctionTable ops g q (x ++ u ++ y ++ z) ≠ correctionTable ops g q (x ++ y ++ v ++ z)⟩

end Cascade.Withdrawal.Revision
