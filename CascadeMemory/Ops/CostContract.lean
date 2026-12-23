import Combined.Public

/-!
# Answers with a proved bound on their whole count

`CostContract` is what a class advertised as efficient owes: answers that are correct, and a proved bound on one
counter that covers the whole call.  The allowance-bounded direct route satisfies it (`publicContract`).

Its refusals include every request with 62 or more unsettled variables and a choice of referents
(`Combined.Public.runCore_wordRange`), where a mask is no longer one word.  The solving stage does not need that limit:
given the two masks, of any length, the extremes plan returns the semantic answer, with no factor `2 ^ g` in its count
(`extremes_answers`).  One tested bit is one step there (`Ops.cgEvalC` on `.var`), which suits a mask held in several
words.  That count leaves out the preparation, the building of the masks and the selection of the plan, and comes with
no certificate or allowance.  A whole run past 62 variables with the conclusions of `Combined.Public.runT_answered`
remains to be built.

Open: does the work counted on the direct path bound a count derived from executing it, primitive by primitive?  To
state this one has to supply a language with an execution semantics, embedded in Lean, and the stages of the path
written in it; over `Ops.Costed` values alone it would say nothing, since any charge can be annotated.  The module
docstring of `Combined.CostAudit` lists the charges that are not derived, and one of them is below the count of
primitives (`Combined.CostP.bOrP_work`).

Open: is there an exact plan for gated routes with gates that are not unate whose work is sub-exponential in the number of
unsettled variables, or a lower bound for a stated class of plans?  Over `Ops.Costed` neither says anything, for the same
reason; one has to supply a closed syntax of programs with derived counts, or a reduction to a standard machine model with
an encoding of requests.  For arbitrary gates such a plan would decide satisfiability in sub-exponential time, since one
edge can be gated by any formula.  The check for unate gates is sufficient and not necessary: it rejects a gate that is
constant (`Reduce.Settlement.unate_rejects_constant`).
-/

set_option autoImplicit false

namespace Cascade.Ops.CostContract

open Prep Reduce Combined Combined.Public
open _root_.Ops

/-- Correct answers to the questions `Q` within a proved bound on the counted work.  The test of the class is part of
`run`, which returns `none` outside it, so that `bound` also covers refusals.

The class is the set of questions on which `run` returns `some`, and no field says how large it is: a run that always
refuses satisfies the structure for every `Correct`.  That an advertised class is answered must be stated and proved
separately.

`work` must count every stage of the call: validation, grounding, selection of a plan, the guard on the allowance,
summaries, hypothetical slices and reporting, and for an evaluator on a reduced view the construction of the view and
its checking.  Lean does not check this: a charge is an annotation of the code (`Ops.Costed`), and a stage without one
must be named beside the contract.  A measured time is evidence about an implementation and is never a `bound`. -/
structure _root_.Cascade.Ops.CostContract {Q A : Type} (Correct : Q → A → Prop) where
  run : Q → Costed (Option A)
  bound : Q → ℕ
  sound : ∀ q a, (run q).val = some a → Correct q a
  work_le : ∀ q, (run q).work ≤ bound q

/-- The direct route under the allowance `B`, from recognition of the request to its outcome.

The count reads as a cost where the total size of the input is below `2 ^ 62`: sizes are sums in `ℕ` whose fit in one
word is assumed and not checked.  Identifiers are only compared, so their size does not matter beyond the cost of one
comparison. -/
def publicContract (B : ℕ) : CostContract fun (q : Catalogue × Input × Request) (v : Verdict) =>
    ∀ σ, ExtendsAt σ q.1 q.2.1 → v = rSemanticAnswer σ q.2.1 q.2.2 where
  run q := let x := publicT q.1 q.2.1 q.2.2 B
    ⟨match x.val with | .answered v _ _ => some v | _ => none, x.work⟩
  bound q := max B (prefixBound q.1 q.2.1 q.2.2)
  sound q v h := by
    dsimp only at h
    split at h
    · rename_i hx
      cases h
      exact (publicT_answered hx).1
    · cases h
  work_le q := publicT_work_le B

theorem extremes_answers {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {CT : ℕ}
    (hs : shapeOf S r = some sh) (hc : classB (rdTOf I sh CT) = true) (hu : (rdTOf I sh CT).unate = true) :
    let rd := rdTOf I sh CT
    let g := rd.U.length
    let x := solveC (shR I.org.n sh) rd I.org.n .extremes (maskTop rd.occ g) (maskBot rd.occ g)
    (∀ σ, ExtendsAt σ S I → Verdict.ofPoss x.val = rSemanticAnswer σ I r) ∧
      ∀ cgM, (∀ q ∈ rd.ces, q.2.size ≤ cgM) →
        x.work ≤ 3 * (rd.chs.length * (sh.ds.length + 2 +
          routeW I.org.n (shR I.org.n sh).ℓ rd.regs.length rd.ces.length cgM + 1) + 1) + 1 := by
  refine ⟨fun σ hσ => ?_, fun cgM h => solveC_work_le (shR I.org.n sh) _ _ .extremes _ _ cgM h⟩
  rw [rdT_occ, rdT_U, solveCT_val]
  exact evalPossT_correct (classBT_sound I sh CT hs hc) .extremes (rdT_unate I sh CT hu) _ (rdT_feas I sh CT) σ hσ

end Cascade.Ops.CostContract
