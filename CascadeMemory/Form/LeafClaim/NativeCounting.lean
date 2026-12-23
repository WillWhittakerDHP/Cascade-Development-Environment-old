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

def pk : Pres := ⟨[1, 2], [], [2], [], [], [(1,2)], [], []⟩
def incidence : Claim := .ex 0 2 (.reach (.names [1]) (.var 0) 1)
#eval Claim.askStd pk incidence
end Cascade.Form.LeafClaim.CountingLimits
