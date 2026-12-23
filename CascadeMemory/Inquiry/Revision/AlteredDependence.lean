import CascadeMemory.Inquiry.Revision.EditRepertoires
import CascadeMemory.Observation.Retention.PartialOperations

/-!
# Revisions that also alter dependence or law

Entries may be withdrawn, added and corrected, and which entry rests on which, or the law by which conclusions are
drawn, may be replaced as well.  Let `j` be the dependence or law in force, and let the conclusion depend on it and on
the set of entries that stand.  If every edit and every replacement is allowed and the one in force is reported, the
least record is the one in force with the conclusion on every set of entries under every alternative
(`fut_edit_relink_iff`).  The present conclusion does not suffice, nor does the conclusion on every set of entries under
the present dependence.  Here `A S j` is the conclusion when the entries `S` stand and `j` is in force.  For inquiries
`j` is the relation "rests on", and `A S j` is the family left by those entries of `S` that rest, directly or through
other entries, on no entry outside `S` (`Inquiry.Depends`).

Changing the question or its interpretation is an operation of the same kind.  With operations that cannot always be
performed, two states have the same future exactly when the same question is in force and, for every question, the same
words can be performed with the same reports (`fut_reinterpret_bind_iff`).  Operations that lead from one kind of state
to another are included: the states are then the disjoint sum of the kinds, and an operation is undefined on the kinds to
which it does not apply.

Open: the least record when only some replacements are allowed, and when the dependence in force is not itself reported.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (Fut)

theorem fut_edit_relink_iff {Tok J O : Type} (A A' : Set Tok → J → O) (E : Set Tok) (j j' : J) :
    Fut (reinterpret edit) (fun x : ((Set Tok → J → O) × Set Tok) × J => (x.2, x.1.1 x.1.2 x.2)) Set.univ
      ((A, E), j) ((A', E), j') ↔ j = j' ∧ A = A' := by
  rw [fut_reinterpret_iff edit (fun i (s : (Set Tok → J → O) × Set Tok) => s.1 s.2 i)]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h _ _ _ => by rw [h]⟩
  have h' : Fut edit (fun s => s.1 s.2) {e | e.2 ⊆ Set.univ} (A, E) (A', E) := fun w _ =>
    funext fun i => h i w fun _ _ => trivial
  exact funext fun S => (fut_edit_iff A A' E Set.univ).1 h' S fun _ _ => .inr trivial

theorem fut_reinterpret_bind_iff {S Op J O : Type} (act : S → Op → Option S) (q : J → S → O) (s s' : S) (j j' : J) :
    Fut (reinterpret fun x o => x.bind (act · o)) (fun x => (x.2, x.1.map (q x.2))) Set.univ (some s, j) (some s', j') ↔
      j = j' ∧ ∀ i (w : List Op), (w.foldlM act s).map (q i) = (w.foldlM act s').map (q i) := by
  rw [fut_reinterpret_iff _ fun i => Option.map (q i)]
  simp only [Observation.Retention.fut_bind_iff, Set.mem_univ, implies_true, true_implies]

end Cascade.Inquiry.Revision
