import CascadeMemory.Form.LeafClaim.CountingLimits
import Form.LeafClaimWitness

/-!
# Equality of bound leaves counts portions

The leaf claim `oneLeaf`, which compares two bound leaves, tells one leaf from two on a pair of completions without
connections on which every formula of `QF` agrees (`native_counts_pair`, `edgeless_pair_agrees`).  Its body is in
neither of the classes of `Claim.bodyClass`.
-/

open Form Form.Pres Cascade.Form.LeafClaim.PortionFormulas Cascade.Form.LeafClaim.PortionFormulas.OneHolder
namespace Cascade.Form.LeafClaim.CountingLimits
open _root_.Form.LeafClaim

def oneLeaf : Claim := .all 0 2 (.all 1 2 (.same 0 1))

theorem native_counts_pair :
    Claim.eval OneHolder.P Gr Env.empty oneLeaf = true ∧
    Claim.eval OneHolder.P (dupC Gr 100 101) Env.empty oneLeaf = false ∧
    Claim.bodyClass oneLeaf = none := by decide

def pk : Pres := ⟨[1, 2], [], [2], [], [], [(1,2)], [], []⟩
def incidence : Claim := .ex 0 2 (.reach (.names [1]) (.var 0) 1)
#eval Claim.askStd pk incidence
end Cascade.Form.LeafClaim.CountingLimits
