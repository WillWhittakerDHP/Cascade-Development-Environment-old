import Cascade.Answer.Which
import Organization.Atoms

/-!
# A which answer is a list of verdicts at one supplier

The correct answer to a `which` question about a well-formed input lists, for each declared description, the verdict of
a yes-or-no question at the organization's supplier (`whichCorrect_iff_supplier`).  The one lemma this needs beyond the
semantics of such questions is `Inquiry.possible_whichQ_iff`: the qualification and the body, added as a law, ask about
one description.
-/

set_option autoImplicit false

namespace Cascade.Answer

theorem whichCorrect_iff_supplier {a : WhichAsk} (hwf : a.I.checkWF = true) (st : WhichStatus) :
    WhichCorrect a st ↔ st = (List.range a.I.nDesc).map fun x =>
      (x, Reference.semanticAnswerA a.I.org.atoms (Inquiry.withWhich a.I a.qual a.body).toA (Inquiry.whichQ a.I x)) := by
  refine Eq.congr_right (List.map_congr_left fun x hx => ?_)
  have h := Inquiry.possible_whichQ_iff a.I a.qual a.body hwf (List.mem_range.1 hx)
  rw [show a.I.org = (Inquiry.withWhich a.I a.qual a.body).org from rfl, ← Organization.Atoms.semanticAnswer_eq]
  simp only [statusSem, semanticAnswer, possSem, Prod.mk.injEq, true_and]
  congr 2 <;> simp [h]

end Cascade.Answer
