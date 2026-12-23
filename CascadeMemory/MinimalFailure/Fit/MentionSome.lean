import CascadeMemory.MinimalFailure.Fit.Basic
import Inquiry.Resolution

/-!
# The disjunctive fit is a mention-some issue (critic, B047)

With responses `P × X` and `R i (p, x) := x ∈ C p i`, `Fits C S` is membership of `S`
in `Inquiry.Resolution.mentionSome R`; a minimal failure is a finite obstruction
(missing face of the nerve of `R`). So m3nmskr4's bounds are witness-size bounds for a
mention-some issue whose response set is a disjoint union over hypotheses.
-/

namespace Cascade.MinimalFailure

variable {ι P X : Type}

/-- Response relation of the disjunctive fit.  The fit set of a record is the set of its common responses.  For the join of
two records the rounds are the two records, a hypothesis fixes which occurrences correspond and how the clocks are
calibrated, and the parameters are the courses: the fit set is the pairs of a hypothesis and a course under which that
one course reproduces both records, and questions about the course are read on it (`Cascade.Answer.Field.Determined`). -/
def fitR (C : P → ι → Set X) : ι → P × X → Prop := fun i q => q.2 ∈ C q.1 i

theorem fits_iff_mem_mentionSome (C : P → ι → Set X) (S : Finset ι) :
    Fits C S ↔ (S : Set ι) ∈ Inquiry.Resolution.mentionSome (fitR C) := by
  constructor
  · rintro ⟨p, x, hx⟩
    exact ⟨(p, x), fun i hi => hx i hi⟩
  · rintro ⟨⟨p, x⟩, hx⟩
    exact ⟨p, x, fun i hi => hx i hi⟩

theorem minFail_iff_mentionSome [DecidableEq ι] (C : P → ι → Set X) (S : Finset ι) :
    MinFail C S ↔
      (S : Set ι) ∉ Inquiry.Resolution.mentionSome (fitR C) ∧
        ∀ r ∈ S, ((S.erase r : Finset ι) : Set ι) ∈ Inquiry.Resolution.mentionSome (fitR C) := by
  simp only [MinFail, fits_iff_mem_mentionSome]

end Cascade.MinimalFailure
