import Cascade.Language.Polarity

/-!
# Where a condition sits: presupposition or body

A condition `c` of a question can be asked with the body (`inBody`) or presupposed (`inPresup`).  Where
the presupposition holds and `c` fails, the first form answers no and the second inapplicable;
everywhere else they agree.  The theorems compute what each form's answers establish and do not say
which form an inquiry should ask.
-/

namespace Cascade.Language.Presupposition.Placement
open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

/-- The question that asks `c` together with the body.  Whether to ask `c` or to presuppose it is the
inquiry's choice of question: where the presupposition holds and `c` fails, a no is available here
and not in `inPresup q c`, though the situation is the same. -/
def inBody (q : Question σ) (c : Formula σ) : Question σ :=
  { q with body := .and c q.body }

/-- The question that presupposes `c`.  Its yes is the yes of `inBody q c`, so reading inapplicable as
no makes the two forms equal; the three answers, or a second test for no, keep them apart. -/
def inPresup (q : Question σ) (c : Formula σ) : Question σ :=
  { q with presup := .and q.presup c }

theorem placement_yes (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inBody q c).answer J = Ans.yes ↔ (inPresup q c).answer J = Ans.yes := by
  rw [(Question.answer_eq_iff_cond _ J).1, (Question.answer_eq_iff_cond _ J).1]
  simp only [Question.yesCond, inBody, inPresup, sat]
  tauto

theorem placement_no_of_presup (q : Question σ) (c : Formula σ) (J : Interp σ E)
    (h : (inPresup q c).answer J = Ans.no) : (inBody q c).answer J = Ans.no := by
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h ⊢
  simp only [Question.noCond, inBody, inPresup, sat] at h ⊢
  tauto

theorem placement_no_split (q : Question σ) (c : Formula σ) (J : Interp σ E)
    (h : (inBody q c).answer J = Ans.no) :
    ((inPresup q c).answer J = Ans.no ∧ sat J Assign.empty c) ∨
    ((inPresup q c).answer J = Ans.inapplicable ∧ ¬ sat J Assign.empty c) := by
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h
  rw [(Question.answer_eq_iff_cond _ J).2.1, (Question.answer_eq_iff_cond _ J).2.2]
  simp only [Question.noCond, Question.inapCond, inBody, inPresup, sat] at h ⊢
  by_cases hc : sat J Assign.empty c <;> tauto

theorem presup_no_establishes (q : Question σ) (c : Formula σ) (Γ : Set (Interp σ E))
    (h : ∀ J ∈ Γ, (inPresup q c).answer J = Ans.no) : ∀ J ∈ Γ, sat J Assign.empty c := by
  intro J hJ
  have h1 := h J hJ
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h1
  simp only [Question.noCond, inPresup, sat] at h1
  exact h1.1.2

theorem body_no_iff (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inBody q c).answer J = Ans.no ↔
      sat J Assign.empty q.presup ∧ ¬ (sat J Assign.empty c ∧ sat J Assign.empty q.body) := by
  rw [(Question.answer_eq_iff_cond _ J).2.1]
  simp only [Question.noCond, inBody, sat]

end Cascade.Language.Presupposition.Placement
