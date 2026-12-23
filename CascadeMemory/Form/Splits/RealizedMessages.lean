import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic

/-!
# Completions of a partial verdict agree on realized pairs of messages

A partial verdict `T` on `U × V` has the value `none` at inadmissible pairs, so the marked profiles of `u` and
`v` are the row `T u` and the column `fun x => T x v`.  Total verdicts that agree with `T` where it is defined agree at
every pair whose two marked profiles occur together at an admitted pair.  Two states whose profiles occur only
separately are not covered (`RivalRoots.Examples.Pump.hole_1001_decides`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

theorem completions_agree {U V O : Type*} {T : U → V → Option O} {F G : U → V → O}
    (hF : ∀ u v, ∀ o ∈ T u v, F u v = o) (hG : ∀ u v, ∀ o ∈ T u v, G u v = o) {u u' : U} {v v' : V}
    (h : (T u v).isSome) (hu : T u = T u') (hv : (T · v) = (T · v')) : F u' v' = G u' v' := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
  have : T u' v' = some o := (congrFun hv u').symm.trans ((congrFun hu v).symm.trans ho)
  rw [hF _ _ o this, hG _ _ o this]

end Cascade.Form.Splits.ProfileTrees
