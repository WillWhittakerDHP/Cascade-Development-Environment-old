import CascadeMemory.Reference.Placement.VaryingPlacement

/-!
# Reports and placement

A report reads the value of an attribute and no structural atom.  So without constraints every supplier admits the same
interpretations, whatever is reported and under whatever policy (`admissibleA_supplier_irrel`): no report supplies,
contradicts or withdraws a placement.  A placement varies only with the supplier, never between interpretations under
one supplier (`constituent_world_free`).  A report can exclude a supplier through a constraint that ties a structural atom
to the reported attribute (`report_excludes_supplier`).  This concerns reports as the input language has them, which name
an attribute and no structural atom.  It does not exclude organizational claims with a source of their own in a larger
language of reports, as in `Reference/Kinds/SourcedOrganization.lean`.
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.Reference.Supplier (noAtoms)

theorem admissibleA_supplier_irrel {I : InputA} (hI : I.constraints = []) (A A' : Atoms) (W : World) :
    AdmissibleA A I W ↔ AdmissibleA A' I W := by
  constructor <;> exact fun h => ⟨h.dom, h.exist, by simp [hI], h.rep⟩

/-- Description 0 denotes bearer 0, whatever has attribute 0 is a constituent of whole 0, and the given reports are
read strictly. -/
def linked (rs : List Report) : InputA :=
  ⟨1, [[some 0]], rs, [(0, .strict)], [.or (.not (.attrIs 0 (.d 0) true)) (.constituent 0 (.d 0))], []⟩

theorem report_excludes_supplier :
    (∃ W, AdmissibleA noAtoms (linked []) W) ∧
    (∀ W, ¬ AdmissibleA noAtoms (linked [⟨0, 0, 0, true⟩]) W) ∧
    ∃ W, AdmissibleA Ain (linked [⟨0, 0, 0, true⟩]) W := by
  have dom : ∀ d, (if d = 0 then some 0 else none : Option Nat) ∈ (linked []).candOf d := by
    rintro (_ | d) <;> simp [linked, InputA.candOf]
  refine ⟨⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩, dom, by simp, ?_, by simp [linked]⟩,
    fun W h => ?_,
    ⟨⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩, dom, by simp, ?_, ?_⟩⟩
  · simp [linked, fsemA, Tm.eval]
  · obtain ⟨b, hb, hv⟩ : ∃ b, W.ref 0 = some b ∧ W.val 0 b = true := by
      simpa [linked, InputA.policyOf, reportHolds] using h.rep _ (List.mem_singleton_self _)
    simpa [linked, fsemA, Tm.eval, hb, hv, noAtoms] using h.cons _ (List.mem_singleton_self _)
  · simp [linked, fsemA, Tm.eval, Ain]
  · simp [linked, InputA.policyOf, reportHolds]

end Cascade.Reference.Placement
