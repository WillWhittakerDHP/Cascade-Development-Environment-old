import Cascade.Answer.Field
import CascadeMemory.Inquiry.Revision.Standings

/-!
# Measurements, requirements and specifications in one record

A record can hold what occurred, what must hold and what was specified.  If only the first restricts the histories, a
measured value that differs from the required and the specified one leaves a family on which both fail: a defect.  If
all three are entered as occurrences, no history is left (`sorts_separate_defect`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.EntrySorts

open Cascade.Answer Cascade.Inquiry.Revision.Standings

/-- What an entry records.  The family of a sorted record is `famOf` with `{occurred}` as the counted standing: the
other entries restrict no history, and one of them that fails throughout a nonempty family reports a defect. -/
inductive EntrySort | occurred | required | specified
  deriving DecidableEq

/-- One quantity, measured as 3, required to be 5 and specified as 4. -/
def threeEntries : EntrySort → ℕ → Prop
  | .occurred, x => x = 3
  | .required, x => x = 5
  | .specified, x => x = 4

theorem sorts_separate_defect :
    let fam (P : Set EntrySort) := famOf Set.univ threeEntries (fun _ => ()) id P ()
    fam Set.univ = ∅ ∧ fam {.occurred} = {3} ∧
      ∀ s ≠ .occurred, Field.Determined (fam {.occurred}) (threeEntries s) False := by
  have h : famOf Set.univ threeEntries (fun _ => ()) id {.occurred} () = {3} := by
    ext x; simp [famOf, Support.fam, threeEntries]
  refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, h, fun s hs => ?_⟩
  · have h₁ : x = 3 := hx.2 .occurred ⟨le_rfl, trivial⟩
    have h₂ : x = 5 := hx.2 .required ⟨le_rfl, trivial⟩
    omega
  · simp only [h]
    cases s <;> simp_all [Field.Determined, threeEntries]

end Cascade.DutyAssignment.Services.EntrySorts
