import CascadeMemory.Withdrawal.Resolution

/-!
# Withdrawal · the criteria at a finite catalogue

At a finite catalogue the criteria for exclusions and determined answers become finite statements;
`minComplete_of_finite` is all that has to be added to the general theorem.  Two of them are the adopted
`Cascade.Support.recorded_iff_support` and `Cascade.Support.essential_iff_forall_support`: each is an unnamed
`example` whose type is that theorem's own statement.
-/

namespace Cascade.Withdrawal.Recovers
open Cascade.Support Cascade.Answer

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- The adopted `Cascade.Support.recorded_iff_support` is `excludes_sub_iff` at a finite catalogue. -/
example : type_of% @Cascade.Support.recorded_iff_support := by
  intro M A P base prem q X _ C R hR
  exact excludes_sub_iff (minComplete_of_finite _ C.finite_toSet) (Finset.coe_subset.2 hR)

/-- The adopted `Cascade.Support.essential_iff_forall_support` is `essential_iff_forall_support'` at a
finite catalogue. -/
example : type_of% @Cascade.Support.essential_iff_forall_support := by
  intro M A P base prem q X _ C hx p
  exact essential_iff_forall_support' (minComplete_of_finite _ C.finite_toSet) hx p

theorem b005_survival [DecidableEq P] (C : Finset P) {C' : Set P} (h : C' ⊆ ↑C) :
    Excludes base prem q X C' ↔ ∃ S, IsSupport base prem q X ↑C S ∧ S ⊆ C' :=
  excludes_sub_iff (minComplete_of_finite _ C.finite_toSet) h

theorem b005_withdraw_survives_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ ∃ S, IsSupport base prem q X ↑C S ∧ Disjoint S Y :=
  exclusion_survives_iff_finite C.finite_toSet Y

theorem b005_withdraw_kills_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    ¬ Excludes base prem q X (↑C \ Y) ↔ ∀ S, IsSupport base prem q X ↑C S → (S ∩ Y).Nonempty :=
  exclusion_dies_iff (minComplete_of_finite _ C.finite_toSet) Y

theorem rr13_delete_keeps_iff [DecidableEq P] (C D : Finset P) :
    Excludes base prem q X ↑(C \ D) ↔ ∃ S, IsSupport base prem q X ↑C S ∧ Disjoint S ↑D := by
  rw [Finset.coe_sdiff]; exact exclusion_survives_iff_finite C.finite_toSet _

theorem rr13_delete_loses_iff [DecidableEq P] (C D : Finset P) :
    ¬ Excludes base prem q X ↑(C \ D) ↔ ∀ S, IsSupport base prem q X ↑C S → (S ∩ ↑D).Nonempty := by
  rw [Finset.coe_sdiff]; exact exclusion_dies_iff (minComplete_of_finite _ C.finite_toSet) _

theorem rr13_determined_sub_iff_support [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) {a : A}
    (hd : Field.Determined (fam base prem (↑C : Set P)) q a) :
    Field.Determined (fam base prem (↑R : Set P)) q a ↔
      ∃ S, IsSupport base prem q {b | b ≠ a} ↑C S ∧ S ⊆ ↑R :=
  determined_sub_iff (minComplete_of_finite _ C.finite_toSet) hd (Finset.coe_subset.2 hR)

end Cascade.Withdrawal.Recovers
