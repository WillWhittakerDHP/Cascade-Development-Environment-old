import CascadeMemory.Withdrawal.Partners.TotalSides
import Mathlib.Data.Set.Card

/-!
# What agreement on tests gives for a class of sides

A class of sides enters only through the fibres it allows, provided that any two allowed fibres occur in two sides of the
class that agree at every other reading (`profileEq_imp_iff_fibres`).  Then agreement on the tests in `𝒮` forces
agreement on `S'` iff no two allowed fibres that meet the same tests differ on `S'`.  For a nonempty type of readings:

* injective sides owe as much as arbitrary relations, the unions of tests (`profileEq_imp_iff_injective`);
* sides with at most `k ≥ 1` related values at each reading owe the `S'` that the tests cover and for which "some entry lies
  in `S'`" is, on the `k`-tuples, saturated for the same conditions on the tests (`profileEq_imp_iff_encard_le`);
* functional sides, the case of one value without the empty fibre, owe the saturated sets, which are the sets obtained
  from the tests by complements and arbitrary unions (`isLeast_sat`).

A middle relation turns the tests of the partners behind it into their preimages (`pequiv_comp_iff`).  So each criterion
is also one for a report that is to stay sufficient after embedding, and, with the preimages as the family that is agreed
on, for a report on a whole that is to serve one of its parts when the whole is split.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

open Set Limits
open Inquiry.Schema.Bridge.Residual (graph)

variable {U T T' V : Type*}

theorem profileEq_imp_iff_fibres {𝓛 : Set (U → T → Prop)} {𝓕 : Set (Set T)} (sub : ∀ L ∈ 𝓛, ∀ u, {t | L u t} ∈ 𝓕)
    (occ : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, ∃ u, {t | L u t} = A ∧ {t | L' u t} = B ∧ ∀ v ≠ u, L v = L' v)
    (𝒮 𝒮' : Set (Set T)) :
    (∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, ProfileEq 𝒮 L L' → ProfileEq 𝒮' L L') ↔
      ∀ S' ∈ 𝒮', ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, (∀ S ∈ 𝒮, (S ∩ A).Nonempty ↔ (S ∩ B).Nonempty) →
        ((S' ∩ A).Nonempty ↔ (S' ∩ B).Nonempty) := by
  constructor
  · intro h S' hS' A hA B hB e
    obtain ⟨L, hL, L', hL', u, rfl, rfl, hv⟩ := occ A hA B hB
    refine h L hL L' hL' (fun v S hS => ?_) u S' hS'
    by_cases hvu : v = u
    · exact hvu ▸ e S hS
    · simp only [Hits, hv v hvu]
  · exact fun h L hL L' hL' e u S' hS' => h S' hS' _ (sub L hL u) _ (sub L' hL' u) (e u)

theorem profileEq_imp_iff_injective [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L ∈ {L : U → T → Prop | Relator.LeftUnique L}, ∀ L' ∈ {L : U → T → Prop | Relator.LeftUnique L},
      ProfileEq 𝒮 L L' → ProfileEq 𝒮' L L') ↔ 𝒮' ⊆ UnionClosure 𝒮 := by
  obtain ⟨u⟩ := ‹Nonempty U›
  rw [← profileEq_imp_iff_subset_unionClosure (U := Unit), profileEq_imp_iff_fibres (𝓕 := univ) (by simp)]
  · refine ⟨fun h L L' e _ S' hS' => h S' hS' {t | L () t} trivial {t | L' () t} trivial (e ()), fun h S' hS' A _ B _ e => ?_⟩
    exact h (fun _ => (· ∈ A)) (fun _ => (· ∈ B)) (fun _ => e) () S' hS'
  · refine fun A _ B _ => ⟨fun v t => v = u ∧ t ∈ A, fun _ _ _ h h' => h.1.trans h'.1.symm,
      fun v t => v = u ∧ t ∈ B, fun _ _ _ h h' => h.1.trans h'.1.symm, u, by simp, by simp, fun v hv => by simp [hv]⟩

theorem profileEq_imp_iff_encard_le [Nonempty U] {k : ℕ} (hk : k ≠ 0) (𝒮 𝒮' : Set (Set T)) :
    let some : Set T → Set (Fin k → T) := fun S => {x | ∃ i, x i ∈ S}
    (∀ L ∈ {L : U → T → Prop | ∀ u, {t | L u t}.encard ≤ k}, ∀ L' ∈ {L : U → T → Prop | ∀ u, {t | L u t}.encard ≤ k},
      ProfileEq 𝒮 L L' → ProfileEq 𝒮' L L') ↔ ∀ S' ∈ 𝒮', S' ⊆ ⋃₀ 𝒮 ∧ Sat (some '' 𝒮) (some S') := by
  intro some
  have hr (x : Fin k → T) (S : Set T) : (S ∩ range x).Nonempty ↔ x ∈ some S :=
    ⟨fun ⟨_, h, i, e⟩ => ⟨i, e ▸ h⟩, fun ⟨i, h⟩ => ⟨_, h, i, rfl⟩⟩
  have card (x : Fin k → T) : (range x).encard ≤ k := by
    simpa [image_univ] using encard_image_le x univ
  have tuple (A : Set T) (hA : A.encard ≤ k) (hne : A.Nonempty) : ∃ x : Fin k → T, range x = A := by
    have := (finite_of_encard_le_coe hA).fintype
    have := hne.to_subtype
    have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    obtain ⟨e⟩ : Nonempty (A ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by
      rwa [encard_eq_coe_toFinset_card, toFinset_card, Nat.cast_le, ← Fintype.card_fin k] at hA)
    exact ⟨_, ((Function.invFun_surjective e.injective).range_comp _).trans Subtype.range_coe⟩
  obtain ⟨u⟩ := ‹Nonempty U›
  have low (A : Set T) (hA : A.encard ≤ k) (v : U) : {t | v = u ∧ t ∈ A}.encard ≤ k :=
    (encard_le_encard (show {t | v = u ∧ t ∈ A} ⊆ A from fun _ h => h.2)).trans hA
  rw [profileEq_imp_iff_fibres (𝓕 := {A | A.encard ≤ k}) (fun _ h => h) fun A hA B hB =>
    ⟨_, low A hA, _, low B hB, u, by simp, by simp, fun v hv => by simp [hv]⟩]
  refine forall₂_congr fun S' _ => ⟨fun h => ⟨fun t ht => ?_, fun x y e => ?_⟩, fun ⟨hc, hs⟩ A hA B hB e => ?_⟩
  · by_contra hn
    have := (h {t} (by simpa using Nat.one_le_iff_ne_zero.2 hk) ∅ (by simp) fun S hS =>
      ⟨fun ⟨_, h, e⟩ => (hn ⟨S, hS, e ▸ h⟩).elim, by simp⟩).1 ⟨t, ht, rfl⟩
    simp at this
  · simpa only [hr] using h _ (card x) _ (card y) (by simpa [hr] using e)
  · have none (B : Set T) (h : ∀ S ∈ 𝒮, ¬ (S ∩ B).Nonempty) : ¬ (S' ∩ B).Nonempty := fun ⟨t, ht, hB⟩ =>
      let ⟨S, hS, h'⟩ := hc ht; h S hS ⟨t, h', hB⟩
    rcases A.eq_empty_or_nonempty with rfl | hA'
    · exact iff_of_false (by simp) (none B fun S hS h => by simpa using (e S hS).2 h)
    rcases B.eq_empty_or_nonempty with rfl | hB'
    · exact iff_of_false (none A fun S hS h => by simpa using (e S hS).1 h) (by simp)
    obtain ⟨x, rfl⟩ := tuple A hA hA'
    obtain ⟨y, rfl⟩ := tuple B hB hB'
    simp only [hr] at e ⊢
    exact hs x y (forall_mem_image.2 e)

theorem isLeast_sat (𝒮 : Set (Set T)) :
    IsLeast {𝒞 : Set (Set T) | 𝒮 ⊆ 𝒞 ∧ (∀ S ∈ 𝒞, Sᶜ ∈ 𝒞) ∧ ∀ F ⊆ 𝒞, ⋃₀ F ∈ 𝒞} {S | Sat 𝒮 S} := by
  refine ⟨⟨fun S hS t t' h => h S hS, fun S hS t t' h => not_congr (hS t t' h), fun F hF t t' h => ?_⟩, ?_⟩
  · exact exists_congr fun S => and_congr_right fun hS => hF hS t t' h
  · rintro 𝒞 ⟨sub, compl, union⟩ S hS
    have cell (t : T) : {t' | ∀ A ∈ 𝒮, t ∈ A ↔ t' ∈ A} ∈ 𝒞 := by
      convert compl _ (union {B | B ∈ 𝒞 ∧ t ∉ B ∧ (B ∈ 𝒮 ∨ Bᶜ ∈ 𝒮)} fun B hB => hB.1) using 1
      ext t'
      simp only [mem_setOf_eq, mem_compl_iff, mem_sUnion, not_exists, not_and]
      refine ⟨fun h B ⟨_, ht, hB⟩ ht' => hB.elim (fun hB => ht ((h B hB).2 ht')) fun hB => (h _ hB).1 ht ht', fun h A hA => ?_⟩
      by_cases ht : t ∈ A
      · exact iff_of_true ht (not_not.1 (h Aᶜ ⟨compl A (sub hA), not_not.2 ht, .inr (by simpa)⟩))
      · exact iff_of_false ht (h A ⟨sub hA, ht, .inl hA⟩)
    convert union ((fun t => {t' | ∀ A ∈ 𝒮, t ∈ A ↔ t' ∈ A}) '' S) (image_subset_iff.2 fun t _ => cell t) using 1
    ext t'
    simp only [sUnion_image, mem_iUnion, mem_setOf_eq, exists_prop]
    exact ⟨fun h => ⟨t', h, fun _ _ => .rfl⟩, fun ⟨t, ht, h⟩ => (hS t t' h).1 ht⟩

theorem pequiv_comp_iff (N : T → T' → Prop) (P' : Set (T' → V → Prop)) (L L' : U → T → Prop) :
    PEquiv P' (Relation.Comp L N) (Relation.Comp L' N) ↔ ProfileEq (Pre N '' Tests P') L L' := by
  rw [pequiv_embed_iff, pequiv_iff_profileEq, tests_embed]

theorem sufficient_after_embedding_functional_iff [Nonempty U] (P : Set (T → V → Prop)) (N : T → T' → Prop)
    (P' : Set (T' → V → Prop)) :
    (∀ f f' : U → T, ProfileEq (Tests P) (graph f) (graph f') →
        PEquiv P' (Relation.Comp (graph f) N) (Relation.Comp (graph f') N)) ↔
      ∀ S' ∈ Tests P', Sat (Tests P) (Pre N S') := by
  simp only [pequiv_comp_iff, profileEq_imp_iff_sat_functional, forall_mem_image]

theorem sufficient_after_embedding_total_iff [Nonempty U] (P : Set (T → V → Prop)) (N : T → T' → Prop)
    (P' : Set (T' → V → Prop)) :
    (∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq (Tests P) L L' →
        PEquiv P' (Relation.Comp L N) (Relation.Comp L' N)) ↔
      ∀ S' ∈ Tests P', Pre N S' ∈ UnionClosure (Tests P) ∨ Pre N S' = univ := by
  simp only [pequiv_comp_iff, Total.profileEq_imp_iff_total, forall_mem_image]

/-- Splitting a whole `L ; N` at the inner cut: the profile that served its partners `P'` serves the partners `Q` of the
part `L` as well. -/
theorem sufficient_after_split_iff [Nonempty U] (N : T → T' → Prop) (P' : Set (T' → V → Prop)) (Q : Set (T → V → Prop)) :
    (∀ L L' : U → T → Prop, PEquiv P' (Relation.Comp L N) (Relation.Comp L' N) → PEquiv Q L L') ↔
      Tests Q ⊆ UnionClosure (Pre N '' Tests P') := by
  simp only [pequiv_comp_iff, pequiv_iff_profileEq Q, profileEq_imp_iff_subset_unionClosure]

end Cascade.Withdrawal.Partners
