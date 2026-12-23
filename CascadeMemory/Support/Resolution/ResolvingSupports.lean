import Cascade.Support

/-!
# A unique support

When the essential premises of a finite catalogue already exclude, they are its only support
(`support_unique_of_essential_excludes`).
-/

namespace Cascade.Support.Resolution
open Cascade.Support

theorem support_unique_of_essential_excludes {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}
    {X : Set A} [DecidableEq P] (C : Finset P) (hC : Excludes base prem q X ↑C)
    (hE : Excludes base prem q X {p | Essential base prem q X ↑C p})
    {S : Set P} (hS : IsSupport base prem q X ↑C S) : S = {p | Essential base prem q X ↑C p} := by
  have hsub : {p | Essential base prem q X ↑C p} ⊆ S :=
    fun p hp => ((essential_iff_forall_support C hC).1 hp).2 S hS
  by_contra hne
  exact hS.2.2 _ ⟨hsub, fun h => hne (Set.Subset.antisymm h hsub)⟩ hE

end Cascade.Support.Resolution
