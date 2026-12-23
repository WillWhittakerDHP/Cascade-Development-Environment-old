import CascadeMemory.Settling.Obstructions.BlockSensitivity
import CascadeMemory.Settling.Obstructions.Limits
import CascadeMemory.Withdrawal.Infinite

/-!
# Tests that ask for one case at a time

With the tests "is it `i`?", one for each case and all accessible, a family in which each case has an acceptable response
is settleable within `n` readings iff some response is acceptable throughout it once at most `n` cases are removed
(`settleable_point_iff`).  So with the case itself as the answer the families that no allowance settles are the infinite
ones (`setOf_never_eq_infSets`), an upper set with no minimal member.

These are also the bit tests on strings promised to contain exactly one `1`.  The question which half holds it has
certificates of one reading and no two disjoint sensitive blocks, yet needs as many readings as a half has places
(`halves`).  So the bounds of decision-tree depth by the product of the certificate sizes of the two answers, and by the
cube of the block sensitivity, which hold for total Boolean functions, fail under a promise.  For a total function,
certificates of opposite answers must disagree at some place.  Here a certificate that reads the `1` in one half and one
that reads it in the other disagree nowhere: a string with two `1`s satisfies both, and only the promise excludes it.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Settling BlockSensitivity _root_.Inquiry.Resolution

variable {X Y : Type} [DecidableEq X]

theorem settleable_point_iff {R : X → Y → Prop} {Γ : Set X} (hR : ∀ x ∈ Γ, ∃ y, R x y) {n : ℕ} :
    Settleable R (fun i x => decide (x = i)) Set.univ n Γ ↔ ∃ S : Set X, S.encard ≤ n ∧ Γ \ S ∈ mentionSome R := by
  induction n generalizing Γ with
  | zero => simp [settleable_zero_iff]
  | succ n ih =>
    have hc (i : X) : cell (fun i x => decide (x = i)) Γ i false = Γ \ {i} := by ext; simp [cell]
    have ih (i : X) := ih (Γ := Γ \ {i}) fun x hx => hR x hx.1
    rw [settleable_succ_iff]
    constructor
    · rintro (h | ⟨i, -, h⟩)
      · exact ⟨∅, by simp, by simpa using h⟩
      · obtain ⟨S, hS, h⟩ := (ih i).1 (hc i ▸ h false)
        exact ⟨insert i S, (Set.encard_insert_le _ _).trans (by push_cast; gcongr),
          by rwa [Set.insert_eq, ← sdiff_sdiff_left]⟩
    · rintro ⟨S, hS, h⟩
      obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
      · exact .inl (by simpa using h)
      refine .inr ⟨i, trivial, fun o => ?_⟩
      cases o with
      | false =>
        refine hc i ▸ (ih i).2 ⟨S \ {i}, ?_, ?_⟩
        · rw [← Set.encard_sdiff_singleton_add_one hi] at hS
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast hS)
        · rwa [sdiff_sdiff_left, Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hi]
      | true =>
        have hy : ∃ y, i ∈ Γ → R i y := by
          by_cases hi : i ∈ Γ
          · exact (hR i hi).imp fun _ h _ => h
          · exact h.imp fun _ _ h => (hi h).elim
        obtain ⟨y, hy⟩ := hy
        refine settleable_mono R _ subset_rfl (Nat.zero_le n) subset_rfl ((settleable_zero_iff ..).2 ⟨y, ?_⟩)
        rintro x ⟨hx, ho⟩
        obtain rfl : x = i := by simpa using ho
        exact hy hx

theorem setOf_never_eq_infSets :
    {Γ | ∀ n, ¬ Settleable Limits.InfiniteFamily.R Limits.InfiniteFamily.t Set.univ n Γ} = Withdrawal.infSets := by
  ext Γ
  refine ⟨fun h hΓ => ?_, fun h n ⟨σ, hw, hs⟩ => Limits.InfiniteFamily.not_settles_infinite σ n Γ hw h hs⟩
  exact h Γ.ncard ((settleable_point_iff fun x _ => ⟨x, rfl⟩).2 ⟨Γ, (hΓ.cast_ncard_eq).ge, 0, by simp⟩)

/- The case `(k, b)` is the string whose only `1` is at place `k` of half `b`. -/
theorem halves (m : ℕ) :
    let R := fun (x : Fin m × Bool) (b : Bool) => x.2 = b
    let t := fun i x : Fin m × Bool => decide (x = i)
    (∀ x, cell t Set.univ x (t x x) ∈ mentionSome R) ∧ (∀ x B xs, ¬ BlockCert R t Set.univ 1 Set.univ x B xs) ∧
      ∀ n, Settleable R t Set.univ n Set.univ ↔ m ≤ n := by
  intro R t
  refine ⟨fun x => ⟨x.2, fun z hz => by simp_all [cell, t, R]⟩, fun x B xs hc => ?_, fun n => ?_⟩
  · have h (j : Fin 2) : x ∈ B j := by
      by_contra hx
      have : xs j = x := by simpa [t] using hc.agree j x ⟨trivial, hx⟩
      exact hc.separated j x.2 ⟨rfl, congrArg Prod.snd this⟩
    exact Set.disjoint_left.1 (hc.disjoint (by decide : (0 : Fin 2) ≠ 1)) (h 0) (h 1)
  · have hb (b : Bool) : (Set.range fun k : Fin m => (k, b)).encard = m := by
      rw [← Set.image_univ, Function.Injective.encard_image (Prod.mk_left_injective b)]; simp
    refine (settleable_point_iff fun x _ => ⟨x.2, rfl⟩).trans ⟨fun ⟨S, hS, b, h⟩ => ?_, fun h => ?_⟩
    · have : (Set.range fun k : Fin m => (k, !b)) ⊆ S := by
        rintro _ ⟨k, rfl⟩
        by_contra hk
        simpa [R] using h _ ⟨trivial, hk⟩
      exact_mod_cast (hb _).ge.trans ((Set.encard_le_encard this).trans hS)
    · refine ⟨_, (hb true).trans_le (by exact_mod_cast h), false, ?_⟩
      rintro ⟨k, b⟩ ⟨-, hk⟩
      cases b
      · rfl
      · exact (hk ⟨k, rfl⟩).elim

end Cascade.Settling.Obstructions
