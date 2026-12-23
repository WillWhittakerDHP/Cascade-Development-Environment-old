import Form.JointBridge

/-!
# Edits that commute with the translations into the joint family, and one that does not

`Form.Joint.ofPres` commutes with every edit of the presentation, and `Form.Joint.ofCore` with withdrawing and appending
reports and changing policies (`ofPres_edit`, `ofCore_edit`). `Form.Joint.form_overlap` and `Form.Joint.core_bridge` are
stated for every input, so they hold again after an edit that keeps their hypotheses; so do
`Form.Pres.askPublic_verdict` and `Cascade.Standin.HandoffExec.handoffAsk_exact`, which compare two procedures on one
input.
`ofCore` drops constraints: after an unsatisfiable one is added the core has no admissible situation, the joint input
still gives the old answer, and the two differ if there was an admissible situation before (`core_bridge_lost`).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint

open _root_.Form _root_.Form.Joint

/-- The attribute claim by which `ofCore` carries a report. -/
def claimOf (r : Report) : JReport := ⟨r.source, .attr r.desc r.attr r.claim⟩

theorem ofPres_edit (e : Pres → Pres) (P : Pres) (xs : List ℕ) :
    ofPres (e P) xs = { ofPres P xs with pres := e P } := rfl

theorem ofCore_edit (I : Input) (P : Pres) (keep : JReport → Bool) (rs : List Report) (p : List (ℕ × Policy)) :
    ofCore { I with reports := I.reports.filter (keep ∘ claimOf) ++ rs, policy := p } P =
      { ofCore I P with reports := (ofCore I P).reports.filter keep ++ rs.map claimOf, policy := p } := by
  simp [ofCore, List.filter_map, claimOf, Function.comp_def]

theorem core_bridge_lost {I : Input} {P : Pres} (hP : Realizable I P) (hc : I.constraints = [])
    (hI : ∃ W, Admissible I W) {q : Question} {q' : JQ} (hpre : ofCoreFml q.presup = some q'.pre)
    (hbody : ofCoreFml q.body = some q'.body) :
    (ofCore { I with constraints := [.ff] } P).jVerdict q' = semanticAnswer I q ∧
      semanticAnswer { I with constraints := [.ff] } q = .noAdmissible ∧
      (ofCore { I with constraints := [.ff] } P).jVerdict q' ≠ semanticAnswer { I with constraints := [.ff] } q := by
  have h₁ : (ofCore { I with constraints := [.ff] } P).jVerdict q' = semanticAnswer I q :=
    core_bridge I P hP hc q q' hpre hbody
  have h₂ : semanticAnswer { I with constraints := [.ff] } q = .noAdmissible :=
    (semanticAnswer_noAdmissible_iff _ q).2 fun ⟨W, hW⟩ => by simpa [fsem] using hW.cons .ff (by simp)
  exact ⟨h₁, h₂, fun h => (semanticAnswer_noAdmissible_iff I q).1 (h₁.symm.trans (h.trans h₂)) hI⟩

end Cascade.Form.Joint
