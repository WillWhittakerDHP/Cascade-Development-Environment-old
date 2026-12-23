import CascadeMemory.Form.LeafClaim.CountingLimits
import Form.LeafClaimWitness
open Form Form.Pres Cascade.Form.LeafClaim.PortionFormulas Cascade.Form.LeafClaim.PortionFormulas.OneHolder
namespace Cascade.Form.LeafClaim.CountingLimits
open _root_.Form.LeafClaim

def oneLeaf : Claim := .all 0 2 (.all 1 2 (.same 0 1))

/-- The leaf language with equality of bound leaves tells one leaf from two, a multiplicity on which every formula of
`QF` agrees on this edgeless pair (`edgeless_pair_agrees`, `allQF_cannot_count`).  The claim nests two universal
quantifiers and lies outside the two classes of bodies the procedure answers.  On completions with connections a copied
leaf can also be told apart by formulas that read connections (`PortionFormulas.OneHolder.dup_not_invariant`). -/
theorem native_counts_pair :
    Claim.eval OneHolder.P Gr Env.empty oneLeaf = true ∧
    Claim.eval OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf = false ∧
    Claim.bodyClass oneLeaf = none := by decide

/-- No claim about the bare completion says that some leaf has a freely valued feature; this fails already at one fixed
completion (`AttributeRepresentations.no_claim_for_free_feature`).  There the valuation varies while the completion
stays.  When cells that vary from one completion to another carry the attribute (`ExistentialAttribution.P`), a claim
can say it, so the two do not conflict, and neither is a representation theorem for all claims and attributes. -/
theorem no_bare_claim_for_free_leak :
    ¬ ∃ p : Claim, ∀ G w, OneHolder.P.Completes G →
      (Claim.holds OneHolder.P G Env.empty p ↔ (PortionFormulas.QF.exs 2 (.feat 30)).holds OneHolder.P G w) := by
  rintro ⟨p, hp⟩
  have yes : (PortionFormulas.QF.exs 2 (.feat 30)).holds OneHolder.P Gr wr2 :=
    ⟨100, by decide, ⟨2, rfl, OneHolder.P.self_mem_ups _⟩, rfl⟩
  have no := (hp Gr (fun _ _ => false) Gr_completes).1 ((hp Gr wr2 Gr_completes).2 yes)
  obtain ⟨l, _, _, h⟩ := no
  exact Bool.noConfusion h

def pk : Pres := ⟨[1, 2], [], [2], [], [], [(1,2)], [], []⟩
def incidence : Claim := .ex 0 2 (.reach (.names [1]) (.var 0) 1)
#eval Claim.askStd pk incidence
end Cascade.Form.LeafClaim.CountingLimits
