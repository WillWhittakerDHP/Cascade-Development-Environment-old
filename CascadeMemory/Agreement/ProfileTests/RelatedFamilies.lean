import CascadeMemory.Agreement.ProfileTests.FiniteMatching
import Mathlib.Data.Set.Finite.Basic

/-!
# Fields of two families read through one vocabulary

Two families of situations, possibly of different types, have equal fields for every Boolean premise and question
when a relation total on both sides preserves the atoms (`field_eq_of_related`).  Old-grain atoms are preserved by a
relation that copies features along a site map (`oldGrain_field_eq`).  Into a finite family, field inclusion is
inclusion of the exact profiles (`field_subset_iff_of_finite`).
-/
set_option autoImplicit false

namespace Cascade.Agreement.ProfileTests

variable {I M N : Type}

theorem field_eq_of_related {Γ : Set M} {Δ : Set N} (p : M → I → Bool) (q : N → I → Bool) (R : M → N → Prop)
    (left : ∀ m ∈ Γ, ∃ n ∈ Δ, R m n) (right : ∀ n ∈ Δ, ∃ m ∈ Γ, R m n) (h : ∀ m n, R m n → p m = q n)
    (f g : Test I) : field (p '' Γ) f g = field (q '' Δ) f g := by
  congr 1
  ext v
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨n, hn, r⟩ := left m hm
    exact ⟨n, hn, (h m n r).symm⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, hm, r⟩ := right n hn
    exact ⟨m, hm, h m n r⟩

theorem field_subset_iff_of_finite {Γ Δ : Set (I → Bool)} (hΔ : Δ.Finite) :
    (∀ f g : Test I, field Γ f g ⊆ field Δ f g) ↔ Γ ⊆ Δ := by
  classical
  rw [field_subset_iff_finiteMatch]
  refine ⟨fun h p hp => ?_, fun h p hp _ => ⟨p, h hp, fun _ _ => rfl⟩⟩
  by_contra hn
  have sep : ∀ q ∈ Δ, ∃ i, q i ≠ p i := fun q hq => Function.ne_iff.1 fun e => hn (e ▸ hq)
  choose i hi using sep
  obtain ⟨q, hq, e⟩ := h p hp (hΔ.toFinset.attach.toList.map fun q : hΔ.toFinset => i q (hΔ.mem_toFinset.1 q.2))
  exact hi q hq (e _ (List.mem_map.2 ⟨(⟨q, hΔ.mem_toFinset.2 hq⟩ : hΔ.toFinset), by simp, rfl⟩))

/-- Atoms at the old grain: the feature `a` (a leak, an attachment of a given thing) is somewhere in the cell `c`, or
the features `a` and `b` are somewhere in one cell. -/
inductive OldAtom (F C : Type)
  | has (a : F) (c : C)
  | coincide (a b : F)

open Classical in
/-- The old-grain atoms of a situation whose features lie at sites, read along the map `π` from sites to old cells. -/
noncomputable def oldProfile {F S C : Type} (π : S → C) (at_ : F → Set S) : OldAtom F C → Bool
  | .has a c => decide (∃ s ∈ at_ a, π s = c)
  | .coincide a b => decide (∃ s ∈ at_ a, ∃ t ∈ at_ b, π s = π t)

/-- `R` is supplied, and relates situations: nothing here constructs a refinement of one presentation by another that
has such an `R` (`Organization.Redescription.LeafSplit.full_split_fields` proves equal fields for one refinement). -/
theorem oldGrain_field_eq {F S C : Type} (π : S → C) {Γ : Set M} {Δ : Set N} (fine : M → F → Set S)
    (coarse : N → F → Set C) (R : M → N → Prop)
    (left : ∀ m ∈ Γ, ∃ n ∈ Δ, R m n) (right : ∀ n ∈ Δ, ∃ m ∈ Γ, R m n)
    (copy : ∀ m n, R m n → ∀ a, coarse n a = π '' fine m a) (f g : Test (OldAtom F C)) :
    field ((fun m => oldProfile π (fine m)) '' Γ) f g = field ((fun n => oldProfile id (coarse n)) '' Δ) f g := by
  refine field_eq_of_related _ _ R left right (fun m n r => ?_) f g
  funext x
  cases x <;> simp [oldProfile, copy m n r, eq_comm]

end Cascade.Agreement.ProfileTests
