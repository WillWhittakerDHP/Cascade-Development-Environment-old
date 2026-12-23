import CascadeMemory.Answer.Polar.Statuses
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations
import Mathlib.Data.Set.Insert

/-!
# Pooling admitted readings

Evidence under an open reading is a family of slices `J r`, one per admitted reading `r ∈ A`, and `ext J A`
(`Sufficiency.PointDetermination.ext`), the pool, is their union.

* A per-case conclusion holds of the pooled evidence iff it holds of every slice (`unary_pool_iff`).
* A pairwise conclusion holds of the pool iff it holds across every *pair* of slices (`pairwise_pool_iff`).
* Evidence `J` *violates* a permitted set `C` when it is nonempty and none of it is permitted,
  `Polar.Statuses.Excluded J (· ∈ C)`.  Every admitted reading violates a fixed permitted set iff every admitted slice
  is nonempty and the pool avoids the set (`robust_violation_iff`).  A violation by the pool passes to the nonempty
  slices (`slice_violates_of_pool`), and not to an empty one (`empty_slice_blocks`).
* If the permitted set varies with the reading, the same evidence can violate it under one reading and not under another
  (`varying_permitted_not_pooled`).
-/

namespace Cascade.Answer.Readings.Pooling

open Polar.Statuses (Excluded)
open Sufficiency.PointDetermination (ext)

variable {R S : Type}

theorem unary_pool_iff (A : Set R) (J : R → Set S) (φ : S → Prop) :
    (∀ x ∈ ext J A, φ x) ↔ ∀ r ∈ A, ∀ x ∈ J r, φ x := by
  constructor
  · intro h r hr x hx; exact h x ⟨r, hr, hx⟩
  · rintro h x ⟨r, hr, hx⟩; exact h r hr x hx

theorem pairwise_pool_iff (A : Set R) (J : R → Set S) (ψ : S → S → Prop) :
    (∀ x ∈ ext J A, ∀ y ∈ ext J A, ψ x y) ↔
      ∀ r ∈ A, ∀ t ∈ A, ∀ x ∈ J r, ∀ y ∈ J t, ψ x y := by
  constructor
  · intro h r hr t ht x hx y hy; exact h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩
  · rintro h x ⟨r, hr, hx⟩ y ⟨t, ht, hy⟩; exact h r hr t ht x hx y hy

theorem robust_violation_iff (A : Set R) (J : R → Set S) (C : Set S) :
    (∀ r ∈ A, Excluded (J r) (· ∈ C)) ↔ (∀ r ∈ A, (J r).Nonempty) ∧ ∀ x ∈ ext J A, x ∉ C := by
  rw [unary_pool_iff]
  constructor
  · intro h; exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  · rintro ⟨h1, h2⟩ r hr; exact ⟨h1 r hr, h2 r hr⟩

theorem pool_violates_of_robust {A : Set R} {J : R → Set S} {C : Set S} (hA : A.Nonempty)
    (h : ∀ r ∈ A, Excluded (J r) (· ∈ C)) : Excluded (ext J A) (· ∈ C) := by
  obtain ⟨r, hr⟩ := hA
  obtain ⟨x, hx⟩ := (h r hr).1
  exact ⟨⟨x, r, hr, hx⟩, ((robust_violation_iff A J C).1 h).2⟩

theorem slice_violates_of_pool {A : Set R} {J : R → Set S} {C : Set S}
    (h : Excluded (ext J A) (· ∈ C)) {r : R} (hr : r ∈ A) (hne : (J r).Nonempty) :
    Excluded (J r) (· ∈ C) :=
  h.anti (fun _ hx => ⟨r, hr, hx⟩) hne

theorem empty_slice_blocks :
    let J : Bool → Set Bool := fun r => if r then {true} else ∅
    Excluded (ext J Set.univ) (· ∈ ({false} : Set Bool)) ∧
      ¬ ∀ r ∈ (Set.univ : Set Bool), Excluded (J r) (· ∈ ({false} : Set Bool)) := by
  intro J
  refine ⟨⟨⟨true, true, trivial, rfl⟩, ?_⟩, fun h => ?_⟩
  · rintro x ⟨r, -, hx⟩
    cases r
    · exact absurd hx (Set.notMem_empty x)
    · rw [Set.mem_singleton_iff.1 hx]; simp
  · obtain ⟨x, hx⟩ := (h false trivial).1
    exact absurd hx (Set.notMem_empty x)

theorem varying_permitted_not_pooled :
    let J : Bool → Set Bool := fun _ => {true}
    let C : Bool → Set Bool := fun r => if r then {false} else {true}
    Excluded (J true) (· ∈ C true) ∧ ¬ Excluded (J false) (· ∈ C false) := by
  intro J C
  refine ⟨⟨⟨true, rfl⟩, fun x hx => ?_⟩, fun h => ?_⟩
  · rw [Set.mem_singleton_iff.1 hx]; simp [C]
  · exact h.2 true rfl (by simp [C, Set.mem_singleton_iff])

end Cascade.Answer.Readings.Pooling
