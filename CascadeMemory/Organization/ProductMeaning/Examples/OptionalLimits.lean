import CascadeMemory.Organization.ProductMeaning.Examples.VentNested
import CascadeMemory.Organization.ProductMeaning.Examples.VentOptional
import CascadeMemory.Organization.ProductMeaning.NestedOptional

/-!
# Optional components and nested classifications: limits on small instances
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.Examples.OptionalLimits
open Cascade.FinHigraph NestedClassification OptionalComponents VentNested VentOptional

/-- With placed markers the constituents of the root are no longer the bearers of the configuration: `90` and `91` record
that a component is absent. -/
theorem marker_constituents (b : ℕ) :
    (ConstituentOf ventOpt.H ventOpt.μF ⟨0, by decide⟩ b ↔ b ∈ [10, 90, 20, 91]) ∧
      (ConstituentOf ventOptBare.H ventOptBare.μF ⟨0, by decide⟩ b ↔ b ∈ [10, 20]) :=
  ⟨(ventOpt.org.mem_constSet ventOpt.acyclic _ b).symm, (ventOptBare.org.mem_constSet ventOptBare.acyclic _ b).symm⟩

/-- A class node over `10` alone, `20` alone, and the product of the two. -/
def alternatives : NSpec where
  m := 6
  kind i := if i = 0 then .cls else if i = 3 then .asp else .leaf
  parent j := if j ≤ 3 then 0 else 3
  test l b := ((l == 1 || l == 4) && b == 10) || ((l == 2 || l == 5) && b == 20)
  bs := [10, 20]

/-- Without markers, an unpartitioned blob over the products of the nonempty sets of components presents the optional
configurations of two disjoint components: each alone, and both.  If the components overlap, a lone value no longer says
which component it fills.  With one product for each nonempty set of components, `n` components take `2 ^ n - 1`
alternatives; a leaf accepting the members of several components can stand for several of them at once. -/
theorem alternatives_root : alternatives.org.wellFormed = true ∧
    ordMeaning alternatives.H alternatives.μF ⟨0, by decide⟩ = [.atom 10, .atom 20, .tup [.atom 10, .atom 20]] := by
  decide

/-- One level of optional components does not reach inside: with no furnace listed, the appliance component is absent from
every configuration, and the water heater `10` with it. -/
theorem vent0_optMeans (os : List (Option (Value ℕ))) :
    OptMeans vent0.H vent0.μF ⟨0, by decide⟩ os ↔ os = [none, some (.atom 30)] := by
  have hc : ∀ c w, compM vent0.H vent0.μF ⟨0, by decide⟩ c w ↔
      w ∈ (vent0.H.component ⟨0, by decide⟩ c).flatMap (ordMeaning vent0.H vent0.μF) := by
    simp [compM, mem_ordMeaning _ _ vent0.acyclic]
  have h1 : ∀ w, ¬ compM vent0.H vent0.μF ⟨0, by decide⟩ 1 w := fun w => by
    rw [hc, show List.flatMap _ _ = [] by decide]; simp
  have h2 : ∀ w, compM vent0.H vent0.μF ⟨0, by decide⟩ 2 w ↔ w = .atom 30 := fun w => by
    rw [hc, show List.flatMap _ _ = [.atom 30] by decide]; simp
  rw [OptMeans, comps, show vent0.H.labels ⟨0, by decide⟩ = [1, 2] by decide]
  constructor
  · rintro ⟨-, h, w, hw⟩
    rcases h with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    rename_i a b
    have ha : a = none := Option.eq_none_iff_forall_ne_some.2 fun w e => h1 w (ha w e)
    subst ha
    obtain rfl : some w = b := by simpa using hw
    rw [(h2 w).1 (hb w rfl)]
  · rintro rfl
    exact ⟨by decide, .cons (fun _ e => by cases e) (.cons (fun w e => by cases e; exact (h2 (.atom 30)).2 rfl) .nil), .atom 30,
      by simp⟩

/-- The compositional reading keeps the water heater. -/
theorem vent0_optOrd : ∃ v, OptOrd vent0.H vent0.μF ⟨0, by decide⟩ v ∧ v.Occurs 10 :=
  (exists_occurs_iff _ _ _ _).2 ((vent0.org.mem_constSet vent0.acyclic _ 10).1 (by decide))

/-- The root is a leaf; below it hangs an aspect node with two leaves that both accept `10`. -/
def belowLeaf : NSpec where
  m := 4
  kind i := if i = 1 then .asp else .leaf
  parent j := if j = 1 then 0 else 1
  test _ b := b == 10
  bs := [10]

/-- Nodes below a leaf are not subblobs of it, but they count for well-formedness. -/
theorem belowLeaf_not_wellFormed :
    (∀ j < belowLeaf.m, j ∉ belowLeaf.subN 0) ∧ belowLeaf.org.wellFormed = false := by decide

end Cascade.Organization.ProductMeaning.Examples.OptionalLimits
