import Cascade.Org
import CascadeMemory.Inquiry.Wanted

/-!
# The compiled admission checks without their fallbacks

The compiled forms of the acyclicity check, of the strict disjointness clause and of atomic disjointness each make one
pass and fall back on the slower check they replace only if that pass fails.  Whether a well-formed organization without
orthogonal components ever reaches a fallback is stated here, not proved.
-/

set_option autoImplicit false

namespace Cascade.FinHigraph.Descendants

/-- **On a well-formed organization in which the subblobs of each blob share one component label, the compiled checks
answer in their first pass**: the heights found from the atomic blobs up decrease along containment, and every bearer
listed at an atomic blob has that blob as its owner.  The disjointness clause then never lists descendants, by the
hypothesis itself (`disjointSourceFast`).  The passes visit each blob, containment pair and bearer at an atomic blob a
bounded number of times, so with array and hash-table operations counted as single steps this is what makes the compiled
admission of the organization linear in them.  With several components the descendant lists can be exponentially long
(`descLen_eq`). -/
def compiled_checks_first_pass : Cascade.Wanted :=
  ⟨∀ O : Org, O.wellFormed = true → (∀ x, O.H.sameComp x = true) →
    (∀ x, ∀ y ∈ O.H.sub x, O.H.heightsFast.getD y.val 0 < O.H.heightsFast.getD x.val 0) ∧
      ∀ x, O.H.sub x = [] → ∀ b ∈ O.μ x, O.ownerOf[b]? = some x.val⟩

end Cascade.FinHigraph.Descendants
