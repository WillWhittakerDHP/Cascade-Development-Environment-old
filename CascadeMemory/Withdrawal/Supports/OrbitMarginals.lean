import CascadeMemory.Withdrawal.Supports.Nogoods
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# When a law on permutations shows in what happens at few points

For a finite group acting on a set, a uniformly chosen element of a subgroup and one of the whole group send `x` to the
same places with the same probabilities exactly when `x` has the same orbit under both.  With `k`-tuples for `x`, the
subgroup agrees with the group on all placements of `k` points exactly when they have the same orbits of `k`-tuples.

For the even permutations of `n` points, no question about at most `n - 2` places has another field than on all
permutations, and `exists_placement_odd_only` gives one about `n - 1` places that does.  This needs every pair to be
allowed (`allowed_only_odd`).

The sign can still be read from small questions about one and the same permutation: it is the product, over the pairs of
places, of `1` or `-1` as the order of the two images is kept or inverted (`Equiv.Perm.sign_eq_prod_prod_Iio`).  All
these answers together decide it.  For `n ≥ 4` no single one distinguishes the even permutations from all, since both
answers occur among each (`field_even_eq`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Supports

open MulAction Equiv

theorem marginal_eq_iff_orbit_eq {G X : Type*} [Group G] [Finite G] [MulAction G X] (H : Subgroup G) (x : X) :
    (∀ y, ({h : H | h • x = y}.ncard : ℚ) / Nat.card H = ({g : G | g • x = y}.ncard : ℚ) / Nat.card G) ↔
      orbit H x = orbit G x := by
  classical
  have key (K : Type _) [Group K] [Finite K] [MulAction K X] (y : X) :
      ({g : K | g • x = y}.ncard : ℚ) / Nat.card K = if y ∈ orbit K x then ((orbit K x).ncard : ℚ)⁻¹ else 0 := by
    split_ifs with hy
    · obtain ⟨g, rfl⟩ := hy
      have e : {k : K | k • x = g • x} = (g * ·) '' (stabilizer K x : Set K) := by
        ext k
        exact ⟨fun hk => ⟨g⁻¹ * k, by simp [mul_smul, show k • x = g • x from hk], by simp⟩,
          by rintro ⟨s, hs, rfl⟩; simp [mul_smul, mem_stabilizer_iff.1 hs]⟩
      have hs : (Nat.card (stabilizer K x) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      rw [e, Set.ncard_image_of_injective _ (mul_right_injective g), ← (stabilizer K x).card_mul_index,
        index_stabilizer, ← Nat.card_coe_set_eq, Nat.cast_mul]
      exact div_mul_cancel_left₀ hs _
    · rw [show {g : K | g • x = y} = ∅ from Set.eq_empty_of_forall_notMem fun g hg => hy ⟨g, hg⟩]
      simp
  refine (forall_congr' fun y => by rw [key H y, key G y]).trans
    ⟨fun h => Set.ext fun y => ?_, fun h y => by rw [h]⟩
  have hp (K : Type _) [Group K] [Finite K] [MulAction K X] : ((orbit K x).ncard : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 ((Set.ncard_pos (Set.finite_range _)).2 (nonempty_orbit x)).ne')
  have := h y
  by_cases h1 : y ∈ orbit H x <;> by_cases h2 : y ∈ orbit G x <;> simp only [h1, h2, if_true, if_false] at this ⊢
  exacts [(hp H this).elim, (hp G this.symm).elim]

theorem field_even_eq {n : ℕ} {A : Type} {dom : Finset (Fin n)} (hcard : dom.card + 2 ≤ n) {q : Perm (Fin n) → A}
    (hq : ∀ σ τ, (∀ x ∈ dom, σ x = τ x) → q σ = q τ) :
    Answer.Field {σ | Perm.sign σ = 1} q = Answer.Field Set.univ q :=
  (Set.image_mono (Set.subset_univ _)).antisymm fun _ ⟨σ, _, h⟩ =>
    let ⟨τ, hτ, hs⟩ := (realized_iff_realized_even (by omega) dom σ (by omega)).1 ⟨σ, fun _ _ => rfl⟩
    ⟨τ, hs, (hq τ σ hτ).trans h⟩

/-- Two points, each allowed only the other: some permutation is allowed and no even one, before anything is placed. -/
theorem allowed_only_odd :
    (∃ σ : Perm (Fin 2), ∀ x, σ x ≠ x) ∧ ∀ σ : Perm (Fin 2), (∀ x, σ x ≠ x) → Perm.sign σ = -1 := by
  decide

end Cascade.Withdrawal.Supports
