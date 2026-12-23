import CascadeMemory.Balance.RecordedDifferences.UncappedOmission

/-!
# Contributors throughout a set of intervals when the omitted outflow of each is known

In interval `i` of `I` the `k` branches share a known outflow `h i`, each passing between `0` and `c i`. With
`0 < c i` and `0 ≤ h i ≤ k * c i`, the least number of branches contributing in every interval of `I` is
`∑ i ∈ I, ⌈h i / c i⌉₊ - (#I - 1) * k`, or `0` if that is negative (`isLeast_contributors_of_profile`). The outflows
need not fix which branches contribute or how many: two branches of cap `1` can pass `1` with any nonempty set of
contributors (`exists_shares_contributors_iff`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

open WindowFeasibility (Shares)

theorem isLeast_contributors_of_profile {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] {k : ℕ} {I : Finset ι} {c h : ι → F} (hc : ∀ i ∈ I, 0 < c i)
    (hh : ∀ i ∈ I, 0 ≤ h i ∧ h i ≤ k * c i) :
    IsLeast {t | ∃ x : ι → Fin k → F, (∀ i ∈ I, x i ∈ Shares k (c i) (h i)) ∧ #{j | ∀ i ∈ I, 0 < x i j} = t}
      (∑ i ∈ I, ⌈h i / c i⌉₊ + k - #I * k) := by
  classical
  have lower : ∀ x : ι → Fin k → F, (∀ i ∈ I, x i ∈ Shares k (c i) (h i)) →
      ∑ i ∈ I, ⌈h i / c i⌉₊ + k - #I * k ≤ #{j | ∀ i ∈ I, 0 < x i j} := fun x hx => by
    have h1 : ∑ i ∈ I, ⌈h i / c i⌉₊ ≤ ∑ i ∈ I, #{j | 0 < x i j} := sum_le_sum fun i hi => by
      rw [Nat.ceil_le, div_le_iff₀ (hc i hi)]
      exact (card_contributors_bounds (a := 0) (hx i hi) fun _ h => h.le).2
    have h2 := card_inf_ge I fun i => ({j | 0 < x i j} : Finset (Fin k))
    have e : (I.inf fun i => ({j | 0 < x i j} : Finset (Fin k))) =
        ({j | ∀ i ∈ I, 0 < x i j} : Finset (Fin k)) := by
      ext j; simp [mem_inf]
    rw [e, sub_mul, one_mul] at h2
    zify at h1
    rw [Nat.sub_le_iff_le_add]
    exact_mod_cast (by linarith : (∑ i ∈ I, (⌈h i / c i⌉₊ : ℤ)) + k ≤ #{j | ∀ i ∈ I, 0 < x i j} + #I * k)
  refine ⟨?_, fun t ⟨x, hx, e⟩ => e ▸ lower x hx⟩
  let f := I.equivFin
  obtain ⟨B, hB, hcard⟩ := exists_sharp_intersection (k := k) (fun t => ⌈h (f.symm t) / c (f.symm t)⌉₊) fun t =>
    Nat.ceil_le.2 ((div_le_iff₀ (hc _ (f.symm t).2)).2 (hh _ (f.symm t).2).2)
  have ex : ∀ i : I, ∃ x ∈ Shares k (c i) (h i), ∀ j, 0 < x j → j ∈ B (f i) := fun ⟨i, hi⟩ => by
    obtain ⟨x, hx, -, h'⟩ := equal_shares (a := 0) (S := B (f ⟨i, hi⟩)) (hc i hi).le (hh i hi).1
      (by simpa using (hh i hi).1) (by
        rw [hB, ← div_le_iff₀ (hc i hi)]; simpa using Nat.le_ceil (h i / c i))
    exact ⟨x, hx, fun j hj => ((h' j).1 hj).1⟩
  choose x hx hxB using ex
  refine ⟨fun i => if hi : i ∈ I then x ⟨i, hi⟩ else 0, fun i hi => by simpa [hi] using hx ⟨i, hi⟩,
    le_antisymm ?_ (lower _ fun i hi => by simpa [hi] using hx ⟨i, hi⟩)⟩
  have hle : #{j | ∀ i ∈ I, 0 < (fun i => if hi : i ∈ I then x ⟨i, hi⟩ else 0) i j} ≤ #(univ.inf B) :=
    card_le_card fun j hj => mem_inf.2 fun t _ => by
      have := (mem_filter.1 hj).2 _ (f.symm t).2
      simpa using hxB (f.symm t) j (by simpa using this)
  have e : ∑ t, (⌈h (f.symm t) / c (f.symm t)⌉₊ : ℤ) = (∑ i ∈ I, ⌈h i / c i⌉₊ : ℕ) := by
    rw [Equiv.sum_comp f.symm fun i : I => (⌈h i / c i⌉₊ : ℤ), Finset.sum_coe_sort I fun i => (⌈h i / c i⌉₊ : ℤ)]
    push_cast; rfl
  rw [e, sub_mul, one_mul] at hcard
  have e' : ((#I * k : ℕ) : ℤ) = #I * k := by push_cast; rfl
  rw [← e'] at hcard
  omega

theorem exists_shares_contributors_iff (S : Finset (Fin 2)) :
    (∃ x ∈ Shares 2 (1 : ℚ) 1, ({j | 0 < x j} : Finset (Fin 2)) = S) ↔ S.Nonempty := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra h
    have := (card_contributors_bounds (a := 0) hx fun _ h => h.le).2
    rw [not_nonempty_iff_eq_empty.1 h] at this
    norm_num at this
  · intro h
    have h1 : (1 : ℚ) ≤ #S := by exact_mod_cast h.card_pos
    obtain ⟨x, hx, -, h'⟩ := equal_shares (a := 0) (S := S) zero_le_one (zero_le_one' ℚ) (by simp) (by simpa using h1)
    exact ⟨x, hx, by ext j; simp [h']⟩

namespace Examples.FourIntervals

theorem two_branches_needed {k : ℕ} {s h : ℕ → ℚ} {x : ℕ → Fin k → ℚ}
    (H : BranchHistory 4 k La Ua r (fun _ => 0) (fun _ => 1 / 3) s h x) :
    2 ≤ k ∧ (k = 2 → 1 / 3 ≤ h 2 ∧ 1 / 3 ≤ h 3) := by
  have h1 := (fixed_start_located H.1).2.1
  have h2 := (H.1.step 2 (by norm_num) (by norm_num)).2.1
  have h3 := (H.1.step 3 (by norm_num) (by norm_num)).2.1
  refine ⟨?_, ?_⟩
  · by_contra hk
    have : (k : ℚ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    linarith
  · rintro rfl
    norm_num at h2 h3
    constructor <;> linarith

end Examples.FourIntervals

end Cascade.Balance.RecordedDifferences
