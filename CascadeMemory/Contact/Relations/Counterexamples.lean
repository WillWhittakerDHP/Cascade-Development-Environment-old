import Mathlib
import CascadeMemory.Contact.Relations.Symmetry
import CascadeMemory.Organization.Occurrence.PairwiseShadow
import CascadeMemory.Contact.Tilings.Circle

/-!
# Counterexamples on invariant contacts and shadow fibres; circle against line

1. `InfiniteContact`: the contact `infC`, overlap or both regions infinite, is symmetric, relates only nonempty
   regions, is implied by overlap, is additive and is invariant under every permutation of the cells.  On `ℕ` it is
   neither overlap nor both-nonempty.  On an infinite cell set no cell adjacency generates it
   (`Contact.Relations.infC_ne_contact`).
2. `ShadowFibres`: a relation that is the only one with its shadow is decomposable (`decomposable_of_unique`).  The
   converse fails: the full relation on `Bool³` shares its shadow with parity (`decomposable_not_unique`).  The shadow
   is also injective on a class that contains a non-decomposable relation (`shadow_injOn_alt`).
3. `CircleFull`: for `n ≥ 3` unit tiles, contact on the circle is contact on the line together with the pair of the
   first and the last tile (`circle_meet_iff`).
-/

/-! ## 1. An invariant contact on an infinite set -/

namespace Cascade.Contact.Relations.Counterexamples.InfiniteContact

open Relations

variable {W : Type}

/-- Overlap, or both regions infinite. -/
def infC (U V : Set W) : Prop := (U ∩ V).Nonempty ∨ (U.Infinite ∧ V.Infinite)

theorem infC_symm {U V : Set W} : infC U V → infC V U := by
  rintro (⟨w, h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨w, h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

theorem infC_nonempty {U V : Set W} : infC U V → U.Nonempty ∧ V.Nonempty := by
  rintro (⟨w, h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨⟨w, h1⟩, ⟨w, h2⟩⟩
  · exact ⟨h1.nonempty, h2.nonempty⟩

theorem infC_of_inter {U V : Set W} : (U ∩ V).Nonempty → infC U V := Or.inl

theorem infC_union_right {U V V' : Set W} : infC U (V ∪ V') ↔ infC U V ∨ infC U V' := by
  unfold infC
  rw [Set.inter_union_distrib_left, Set.union_nonempty, Set.infinite_union]
  tauto

theorem infC_invariant (σ : Equiv.Perm W) (U V : Set W) :
    infC U V ↔ infC (σ '' U) (σ '' V) := by
  unfold infC
  rw [← Set.image_inter σ.injective, Set.image_nonempty,
    Set.infinite_image_iff σ.injective.injOn, Set.infinite_image_iff σ.injective.injOn]

theorem infC_ne_overlap : (infC : Set ℕ → Set ℕ → Prop) ≠ overlap := by
  intro h
  have hE : ({n | Even n} : Set ℕ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k)
      (fun a b h => by simpa using h) (fun k => ⟨k, by ring⟩)
  have hO : ({n | Odd n} : Set ℕ).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simpa using h) (fun k => ⟨k, rfl⟩)
  have : infC {n : ℕ | Even n} {n | Odd n} := Or.inr ⟨hE, hO⟩
  rw [h] at this
  obtain ⟨w, h1, h2⟩ := this
  exact (Nat.not_even_iff_odd.2 h2) h1

theorem infC_ne_bothNonempty : (infC : Set ℕ → Set ℕ → Prop) ≠ bothNonempty := by
  intro h
  have : bothNonempty ({0} : Set ℕ) {1} := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  rw [← h] at this
  rcases this with ⟨w, h1, h2⟩ | ⟨h1, -⟩
  · simp at h1 h2; omega
  · exact h1 (Set.finite_singleton 0)

end Cascade.Contact.Relations.Counterexamples.InfiniteContact

/-! ## 2. Fibres of the shadow map -/

namespace Cascade.Contact.Relations.Counterexamples.ShadowFibres

open Organization.Occurrence.PairwiseShadow

variable {A B C : Type}

theorem decomposable_of_unique {R : A → B → C → Prop}
    (h : ∀ R', shadow R' = shadow R → R' = R) : Decomposable R :=
  h _ (shadow_join_shadow R)

open Organization.Occurrence.Parity in
theorem decomposable_not_unique :
    Decomposable (fun _ _ _ : Bool => True) ∧
      ∃ R', R' ≠ (fun _ _ _ : Bool => True) ∧ shadow R' = shadow (fun _ _ _ : Bool => True) :=
  ⟨top_decomposable, par, par_ne_top, shadow_par_eq_top⟩

open Organization.Occurrence.Parity in
theorem shadow_injOn_alt :
    Set.InjOn (shadow (A := Bool) (B := Bool) (C := Bool))
      ({R | Decomposable R ∧ R ≠ fun _ _ _ => True} ∪ {par}) ∧ ¬ Decomposable par := by
  refine ⟨?_, par_not_decomposable⟩
  have key : ∀ R : Bool → Bool → Bool → Prop, Decomposable R →
      shadow R = shadow par → R = fun _ _ _ => True := fun R hR h =>
    shadow_injOn_decomposable hR top_decomposable (h.trans shadow_par_eq_top)
  rintro R (⟨hR, hRt⟩ | hR) R' (⟨hR', hR't⟩ | hR') h
  · exact shadow_injOn_decomposable hR hR' h
  · rw [Set.mem_singleton_iff] at hR'; subst hR'; exact absurd (key R hR h) hRt
  · rw [Set.mem_singleton_iff] at hR; subst hR; exact absurd (key R' hR' h.symm) hR't
  · rw [Set.mem_singleton_iff] at hR hR'; rw [hR, hR']

end Cascade.Contact.Relations.Counterexamples.ShadowFibres

/-! ## 3. Circle versus line, every pair -/

namespace Cascade.Contact.Relations.Counterexamples.CircleFull

open Tilings.Circle

theorem circle_meet_iff {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n) :
    (circleTile n i ∩ circleTile n j).Nonempty ↔
      (lineTile i ∩ lineTile j).Nonempty ∨ (i = 0 ∧ j = n - 1) ∨ (i = n - 1 ∧ j = 0) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    simp only [lineTile, Set.mem_Icc] at hx hy
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmem := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (n : ℝ))).1 hxy.symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    rw [zsmul_eq_mul] at hk
    have hk1 : (k : ℝ) * n ≤ 1 * n := by linarith
    have hk2 : (-1 : ℝ) * n ≤ (k : ℝ) * n := by linarith
    have hk1' : (k : ℝ) ≤ 1 := le_of_mul_le_mul_right hk1 hp
    have hk2' : (-1 : ℝ) ≤ k := le_of_mul_le_mul_right hk2 hp
    have hkle : k ≤ 1 := by exact_mod_cast hk1'
    have hkge : -1 ≤ k := by exact_mod_cast hk2'
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- y = x - n: forces y = 0, x = n
      push_cast at hk
      have hx' : x = n := by linarith
      have hy' : y = 0 := by linarith
      right; right
      constructor
      · have : (n : ℝ) - 1 ≤ i := by linarith
        have : n - 1 ≤ i := by rw [← hn1] at this; exact_mod_cast this
        omega
      · have : (j : ℝ) ≤ 0 := by linarith
        have : j ≤ 0 := by exact_mod_cast this
        omega
    · push_cast at hk
      left
      exact ⟨x, ⟨hx.1, hx.2⟩, ⟨by linarith, by linarith⟩⟩
    · push_cast at hk
      have hy' : y = n := by linarith
      have hx' : x = 0 := by linarith
      right; left
      constructor
      · have : (i : ℝ) ≤ 0 := by linarith
        have : i ≤ 0 := by exact_mod_cast this
        omega
      · have : (n : ℝ) - 1 ≤ j := by linarith
        have : n - 1 ≤ j := by rw [← hn1] at this; exact_mod_cast this
        omega
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨x, h1, h2⟩ := h
      exact ⟨_, ⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
    · exact circle_first_last_meet (by omega)
    · rw [Set.inter_comm]; exact circle_first_last_meet (by omega)

end Cascade.Contact.Relations.Counterexamples.CircleFull
