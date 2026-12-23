import Organization.ProductMeaning
import CascadeMemory.Organization.ProductMeaning.NestedClassification

open Cascade.Organization.ProductMeaning.NestedClassification (Kind NSpec)
open Cascade.Organization.ProductMeaning.NestedClassification.NSpec (H N cells org par subN tkids μF μN)


/-!
# Classifications by perspectives compared with nested classifications

`toN` presents a classification by perspectives as a nesting of depth one.  For a well-tagged `S`,
`(toN S).NoShare ↔ S.OnePersp` (`noShare_iff` in `PerspectivesAsNesting`), so by `NSpec.wellFormed_iff` the presentation
`(toN S).org` is well formed iff `S.bs.Nodup` and `S.OnePersp`.  The instances here illustrate this; `pxDup` shows that the
`Nodup` conjunct is a real difference from `Spec.prodOrg`, and `untagged_nspec_not_wf` that the tagging is needed.
-/

namespace Cascade.Organization.ProductMeaning.NestedComparison
open Cascade Cascade.FinHigraph _root_.Organization.CellGen

/-- Depth-one translation of a release classification: root aspect node `0`, class node `1 + p` per
perspective, leaf `1 + np + k` per class `k`, hung below `1 + ks[k]`. -/
def toN (S : Spec) : NSpec where
  m := 1 + S.np + S.K
  kind i := if i = 0 then .asp else if i ≤ S.np then .cls else .leaf
  parent j := if j ≤ S.np then 0 else 1 + S.ks.getD (j - 1 - S.np) 0
  test l b := S.cls (l - 1 - S.np) b
  bs := S.bs

/-! ## 1. The `Nodup` conjunct is an artifact of one-cell-per-listed-bearer -/

/-- `Px.spec` with bearer `100` listed twice. -/
def pxDup : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200, 100]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

/-- The release's signature-cell product presentation is well formed with a duplicated listing … -/
theorem pxDup_release_wf : pxDup.prodOrg.wellFormed = «true» := pxDup.prod_wellFormed_iff.2 (by decide)

/-- … while the NSpec presentation of the same classification is not (two cells hold `100`). -/
theorem pxDup_nspec_not_wf : (toN pxDup).org.wellFormed = «false» := by decide

/-! ## 2. Agreement on well-tagged instances

Instances of `noShare_iff` with `NSpec.wellFormed_iff` and `Spec.prod_wellFormed_iff`, for listings without repetition. -/

theorem agree_px : (toN Px.spec).org.wellFormed = Px.spec.prodOrg.wellFormed := by decide
theorem agree_spec3 : (toN spec3).org.wellFormed = spec3.prodOrg.wellFormed := by decide
theorem agree_specW : (toN Px.specW).org.wellFormed = Px.specW.prodOrg.wellFormed := by decide
theorem agree_spec0 : (toN Px.spec0).org.wellFormed = Px.spec0.prodOrg.wellFormed := by decide
theorem agree_unclassified :
    (toN Boundary.unclassifiedSpec).org.wellFormed =
      Boundary.unclassifiedSpec.prodOrg.wellFormed := by decide

/-! ## 3. Untagged classes have no place in an NSpec tree -/

/-- Release: a class tagged `5` (no such perspective) is ignored; well formed. -/
theorem untagged_release_wf : Boundary.untaggedSpec.prodOrg.wellFormed = «true» :=
  Boundary.untaggedSpec.prod_wellFormed_iff.2 (by decide)

/-- NSpec: every node lies in the root's tree (`par j < j`, default root), so the untagged class's
leaf becomes a third component of the root and shares bearer `100`. -/
theorem untagged_nspec_not_wf : (toN Boundary.untaggedSpec).org.wellFormed = «false» := by decide

/-! ## 4. Meanings agree where both are well formed (computed) -/

/-- `root_meaning_iff` gives this for every well-tagged classification. -/
theorem px_root_same :
    ordMeaning (toN Px.spec).H (toN Px.spec).μF ⟨0, by decide⟩ =
      ordMeaning Px.spec.prodH Px.spec.μF Px.spec.rootF := by decide

end Cascade.Organization.ProductMeaning.NestedComparison
