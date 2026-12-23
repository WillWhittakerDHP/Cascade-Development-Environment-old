import CascadeMemory.Support.Transversals.ViolationFamily

/-!
# The empty violation set and the empty family

A situation in the background with an unwanted answer that violates nothing in `C` keeps `C` from excluding
(`not_excludes_of_empty_viol`), so `C` contains no support.  With no such answer in the background, `∅` is the only
support in any `C` (`empty_unique_support`).
-/

namespace Cascade.Support.Transversals
open Cascade.Support

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

theorem not_excludes_of_empty_viol {C : Set P} {m : M} (hm : m ∈ base) (hX : q m ∈ X)
    (hv : viol prem C m = ∅) : ¬ Excludes base prem q X C := by
  intro hex
  obtain ⟨p, -, hp⟩ := (excludes_iff_meets_viol base prem q X subset_rfl).1 hex m hm hX
  rw [hv] at hp; exact hp

theorem empty_unique_support (C : Set P) (hno : ∀ m ∈ base, q m ∉ X) (S : Set P) :
    IsSupport base prem q X C S ↔ S = ∅ := by
  have hall : ∀ T : Set P, ∀ m ∈ base, q m ∈ X → (T ∩ viol prem C m).Nonempty :=
    fun T m hm hX => absurd hX (hno m hm)
  rw [isSupport_iff_minimal_transversal]
  constructor
  · rintro ⟨-, -, hmin⟩
    by_contra hne
    exact hmin ∅ (Set.empty_ssubset.2 (Set.nonempty_iff_ne_empty.2 hne)) (hall ∅)
  · rintro rfl
    exact ⟨Set.empty_subset _, hall ∅, fun T hT => absurd (Set.empty_subset T) hT.2⟩

end Cascade.Support.Transversals
