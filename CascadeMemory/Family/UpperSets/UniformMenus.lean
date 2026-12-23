import CascadeMemory.Family.UpperSets.Boundary
import Cascade.Support

/-!
# Uniform menus of interval classes, and the class realized by independent atomic premises

A menu identifies every member of an interval class with bounds `L ⊆ H`, both upward closed, exactly when it
contains `H \ L`, everything the bounds leave open (`forall_determinesIn_interval_iff`).  When every valuation of the atoms is possible and each premise and the
question is an atom, a set of premises suffices exactly when one of its members is the question
(`excludes_atom_iff`).  So the sufficient sets are those that meet a fixed set `A`, and a family that needs two
premises together is not realized.  With three or more premises this is a restriction under one fixed report:
among the upward-closed families that give the same replies with no premises, with all of them and with all but
one, those that meet a fixed set are a proper subclass (`meeting_ssubset`), since "at least two premises" and "at
least one" give the same replies there.  `determinesIn_meeting_iff` gives the certificates of the class.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets.UniformMenus
open Boundary Cascade.Support

theorem forall_determinesIn_interval_iff {α : Type*} [PartialOrder α] {L H D : Set α} (hL : IsUpperSet L)
    (hH : IsUpperSet H) (hLH : L ⊆ H) :
    (∀ U ∈ Interval L H, DeterminesIn (Interval L H) D U) ↔ H \ L ⊆ D := by
  constructor
  · rintro h x ⟨hxH, hxL⟩
    by_contra hxD
    have hU : L ∪ Set.Ici x ∈ Interval L H := ⟨hL.union (isUpperSet_Ici x), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH hy hxH⟩
    have hV : L ∪ Set.Ioi x ∈ Interval L H := ⟨hL.union (isUpperSet_Ioi x), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH (le_of_lt hy) hxH⟩
    have := h _ hU _ hV <| by
      ext y
      by_cases hy : y = x
      · simp [hy, hxD]
      · simp [le_iff_lt_or_eq, Ne.symm hy]
    have hx : x ∈ L ∪ Set.Ioi x := this ▸ .inr le_rfl
    exact hx.elim hxL (lt_irrefl x)
  · rintro h U ⟨-, hLU, hUH⟩ V ⟨-, hLV, hVH⟩ he
    ext x
    by_cases hx : x ∈ H \ L
    · simpa [h hx] using Set.ext_iff.1 he x
    · exact ⟨fun hV => hLU (by_contra fun hn => hx ⟨hVH hV, hn⟩),
        fun hU => hLV (by_contra fun hn => hx ⟨hUH hU, hn⟩)⟩

section Atoms
variable {P T : Type}

theorem excludes_atom_iff (f : P → T) (t : T) (S : Set P) :
    Excludes Set.univ (fun p (m : T → Prop) => m (f p)) (fun m => m t) {False} S ↔
      (S ∩ {p | f p = t}).Nonempty := by
  constructor
  · intro h
    by_contra hn
    exact h (· ≠ t) ⟨trivial, fun p hp e => hn ⟨p, hp, e⟩⟩ (by simp)
  · rintro ⟨p, hp, rfl⟩ m hm hF
    exact (Set.mem_singleton_iff.1 hF).mp (hm.2 p hp)

theorem meeting_ne_nontrivial [Nontrivial P] (A : Set P) :
    {S : Set P | (S ∩ A).Nonempty} ≠ {S | S.Nontrivial} := fun h => by
  obtain ⟨p, -, hp⟩ := (Set.ext_iff.1 h Set.univ).2 Set.nontrivial_univ
  exact Set.not_nontrivial_singleton ((Set.ext_iff.1 h {p}).1 ⟨p, rfl, hp⟩)

theorem meeting_ssubset (hP : ∀ p q : P, ∃ r, r ≠ p ∧ r ≠ q) [Nonempty P] :
    {U : Set (Set P) | (∃ A, U = {S | (S ∩ A).Nonempty}) ∧ ∅ ∉ U ∧ Set.univ ∈ U ∧ ∀ p, {p}ᶜ ∈ U} ⊂
      {U | IsUpperSet U ∧ ∅ ∉ U ∧ Set.univ ∈ U ∧ ∀ p, {p}ᶜ ∈ U} := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨q, hq, -⟩ := hP p p
  have : Nontrivial P := ⟨q, p, hq⟩
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨⟨A, rfl⟩, h⟩
    exact ⟨fun S T hST hS => hS.mono (Set.inter_subset_inter_left A hST), h⟩
  · obtain ⟨⟨A, hA⟩, -⟩ := @h {S | S.Nontrivial} ⟨fun S T hST hS => Set.Nontrivial.mono hS hST,
      Set.not_nontrivial_empty, Set.nontrivial_univ, fun p => by
        obtain ⟨q, hq, -⟩ := hP p p
        obtain ⟨r, hr, hrq⟩ := hP p q
        exact ⟨q, hq, r, hr, hrq.symm⟩⟩
    exact meeting_ne_nontrivial A hA.symm

theorem determinesIn_meeting_iff (D : Set (Set P)) (A : Set P) :
    DeterminesIn (Set.range fun B : Set P => {S : Set P | (S ∩ B).Nonempty}) D {S | (S ∩ A).Nonempty} ↔
      (∀ p ∈ A, ∃ S ∈ D, S ∩ A = {p}) ∧ ∀ p ∉ A, ∃ S ∈ D, p ∈ S ∧ Disjoint S A := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> by_contra! hn
    · have := h _ ⟨A \ {p}, rfl⟩ <| by
        ext S
        refine and_congr_left fun hS => ⟨fun ⟨x, hx, hA⟩ => ⟨x, hx, hA.1⟩, fun ⟨x, hx, hA⟩ => ?_⟩
        by_contra hc
        have hall : ∀ y ∈ S ∩ A, y = p := fun y hy => by_contra fun hne => hc ⟨y, hy.1, hy.2, hne⟩
        exact hn S hS (Set.eq_singleton_iff_unique_mem.2 ⟨hall x ⟨hx, hA⟩ ▸ ⟨hx, hA⟩, hall⟩)
      obtain ⟨x, rfl, hx⟩ := (Set.ext_iff.1 this {p}).2 ⟨p, rfl, hp⟩
      exact hx.2 rfl
    · have := h _ ⟨insert p A, rfl⟩ <| by
        ext S
        refine and_congr_left fun hS => ⟨fun ⟨x, hx, hA⟩ => ?_, fun ⟨x, hx, hA⟩ => ⟨x, hx, .inr hA⟩⟩
        rcases hA with rfl | hA
        · exact Set.not_disjoint_iff_nonempty_inter.1 (hn S hS hx)
        · exact ⟨x, hx, hA⟩
      obtain ⟨x, rfl, hx⟩ := (Set.ext_iff.1 this {p}).1 ⟨p, rfl, .inl rfl⟩
      exact hp hx
  · rintro ⟨h1, h2⟩ _ ⟨B, rfl⟩ he
    have hD : ∀ S ∈ D, ((S ∩ B).Nonempty ↔ (S ∩ A).Nonempty) := fun S hS => by
      simpa [hS] using Set.ext_iff.1 he S
    suffices B = A by rw [this]
    have hBA : B ⊆ A := fun p hp => by
      by_contra hA
      obtain ⟨S, hS, hpS, hd⟩ := h2 p hA
      exact Set.not_disjoint_iff_nonempty_inter.2 ((hD S hS).1 ⟨p, hpS, hp⟩) hd
    refine hBA.antisymm fun p hp => ?_
    obtain ⟨S, hS, hSA⟩ := h1 p hp
    obtain ⟨x, hx, hxB⟩ := (hD S hS).2 (hSA ▸ Set.singleton_nonempty p)
    have : x = p := hSA.subset ⟨hx, hBA hxB⟩
    exact this ▸ hxB

end Atoms

end Cascade.Family.UpperSets.UniformMenus
