import CascadeMemory.Inquiry.Revision.Acts

/-!
# Three accounts of one retraction

Entry `0` is retracted.  Entry `1` is its copy, entered by another source, and entry `2` an independent report by the
source of entry `0`; all three say the same.  Withdrawing whatever the source said reopens the question.  Withdrawing the
identified entry with what rests on it leaves the question settled, and so does upholding an objection that suspends
its target alone (`famObj`); these two differ once entry `2` is withdrawn as well (`accounts_of_retraction`).  So
agreement on the present answer is not agreement on later edits.

Where standing is inherited through justifications, an upheld objection takes the copy with it, as a withdrawal does
(`Justification.objection_is_withdrawal`, `Justification.Examples.Copy.upheld_objection_removes_copy`).  There the
two differ in how they end.

An objection can itself be defeated, and then its target counts again (`keeps`, `Objection.three_states`); a withdrawal
stands until the entry is readmitted.  Here a withdrawal removes an entry altogether.  In a ledger that counts
occurrences it removes one of them, and an entry asserted twice still stands
(`Histories.Edits.withdraw_one_occurrence`).

On readmission the accounts differ again: a withdrawal by filtering does not bring the copy back
(`Counterexamples.readmit_does_not_restore_copy`), and persistent justifications do
(`Justification.Examples.Copy.readmit_restores_copy`).  Selection of the latest entry retracts nothing: a
contrary entry replaces the value in force (`Bitemporal.changed_vs_wrong`).  The family now admitted does not show what
was answered before (`AsOf.present_forgets_past_answer`); a log with the stages of its entries does.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem accounts_of_retraction :
    let I : Inquiry Bool (Fin 3) := ⟨.univ, fun _ m => m = true, fun t s => t = 1 ∧ s = 0, .univ⟩
    let source : Fin 3 → Bool := ![false, true, false]
    let objected : Fin 3 → Status := ![.upheld, .none, .none]
    (I.withdraw {t | source t = source 0}).fam = .univ ∧
      (I.withdraw {0}).fam = {true} ∧ famObj I objected true = {true} ∧
      ((I.withdraw {0}).withdraw {2}).fam = .univ ∧ famObj (I.withdraw {2}) objected true = {true} := by
  intro I source objected
  have dep (t s : Fin 3) : I.Depends t s ↔ t = s ∨ t = 1 ∧ s = 0 := by
    refine ⟨fun h => ?_, ?_⟩
    · induction h with
      | refl => exact .inl rfl
      | tail _ h ih => obtain ⟨rfl, rfl⟩ := h; simp_all
    · rintro (rfl | h)
      exacts [.refl, .single h]
  rw [I.withdraw_withdraw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext m <;>
    simp only [Inquiry.fam, famObj, Support.fam, Inquiry.withdraw, dep] <;>
    simp [I, source, objected, keeps, Fin.forall_fin_succ]

end Cascade.Inquiry.Revision
