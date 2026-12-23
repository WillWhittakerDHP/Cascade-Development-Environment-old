import CascadeMemory.Language.Presupposition.Placement

/-!
# What the answers of the two placements of a condition entail

Over any family `Γ` of interpretations, a no of the question that asks `c` with its body entails `c` throughout `Γ` iff
the presupposition already entails `c` there (`body_no_entails_iff`).  The question that presupposes `c` answers
inapplicable where the other form does, and where that form answers no and `c` fails (`presup_inap_iff`).
-/

namespace Cascade.Language.Presupposition.Placement
open Cascade Cascade.Language Placement

variable {σ : Signature} {E : Type}

theorem body_no_entails_iff (q : Question σ) (c : Formula σ) (Γ : Set (Interp σ E)) :
    (∀ J ∈ Γ, (inBody q c).answer J = Ans.no → sat J Assign.empty c) ↔
    (∀ J ∈ Γ, sat J Assign.empty q.presup → sat J Assign.empty c) := by
  constructor
  · intro h J hJ hp
    by_contra hc
    exact hc (h J hJ ((body_no_iff q c J).2 ⟨hp, fun h' => hc h'.1⟩))
  · intro h J hJ hno
    exact h J hJ ((body_no_iff q c J).1 hno).1

theorem presup_inap_iff (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inPresup q c).answer J = Ans.inapplicable ↔
      (inBody q c).answer J = Ans.inapplicable ∨
      ((inBody q c).answer J = Ans.no ∧ ¬ sat J Assign.empty c) := by
  rw [(Question.answer_eq_iff_cond _ J).2.2, (Question.answer_eq_iff_cond _ J).2.2,
    (Question.answer_eq_iff_cond _ J).2.1]
  simp only [Question.noCond, Question.inapCond, inBody, inPresup, sat]
  tauto

end Cascade.Language.Presupposition.Placement
