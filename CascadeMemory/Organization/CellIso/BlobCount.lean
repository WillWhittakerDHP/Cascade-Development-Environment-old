import CascadeMemory.Organization.CellIso.ListedClassification
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The obstruction to a listed isomorphism is a count of blobs

`number` always embeds the cell organization in the generated one, so only a surplus generated blob can prevent an
isomorphism.  Injectivity of the cell map does not detect it: see `duplicate_cell_injective`.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellIso.ListedClassification
open _root_.Organization.Perspectives _root_.Organization.CellIso _root_.Organization.CellGen

theorem listedIso_iff_card (S : Spec) :
    Nonempty (HigraphIso (CellOrg S.toClsL) (Cascade.Correspondence.Harel.toSource S.H)) ↔
      Nat.card (Blob S.toClsL) = S.n := by
  refine ⟨fun ⟨e⟩ => (Nat.card_congr e.blob).trans (Nat.card_fin _), fun h => ?_⟩
  have hs := ((Nat.bijective_iff_injective_and_card (number S)).2
    ⟨number_injective S, h.trans (Nat.card_fin _).symm⟩).2
  refine (listedIso_iff_wellTagged S).2 fun k hk => ?_
  by_contra bad
  obtain ⟨u, hu⟩ := hs (S.clsF hk)
  exact bad_class_missed S ⟨k, hk⟩ bad u hu

end Cascade.Organization.CellIso.ListedClassification
