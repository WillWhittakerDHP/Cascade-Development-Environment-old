import CascadeMemory.Settling.Obstructions.BlockSensitivity
import CascadeMemory.Settling.Obstructions.Limits
import CascadeMemory.Withdrawal.Infinite

/-!
# Tests that ask for one case at a time

With the tests "is it `i`?", one for each case and all accessible, a family in which each case has an acceptable
response is settleable within `n` readings iff some response is acceptable throughout it once at most `n` cases are
removed (`settleable_point_iff`).  So with the natural number itself as the answer the families that no allowance
settles are the infinite ones (`setOf_never_eq_infSets`).

These are also the bit tests on strings with exactly one `1`.  With two halves of `m` places and the case `(k, b)` read
as the string whose `1` is at place `k` of half `b`, the question which half holds the `1` has certificates of one
reading and no block-sensitivity certificate at allowance `1`, yet needs `m` readings (`halves`).  The value of a
function of all strings is settled within the product of the sizes that suffice for certificates of its two values
(`settleable_mul_of_certificates`), and, for finitely many bits, within `b ^ 3` readings if no case has `b + 1` disjoint
sensitive blocks (`settleable_cube_of_blockCert`).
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

open Settling BlockSensitivity _root_.Inquiry.Resolution

section Total

variable {ι O : Type} {A : Set ι}

theorem settleable_card_add_of_cells {X Y : Type} [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {n : ℕ}
    (T : Finset ι) (hT : ↑T ⊆ A) {Γ : Set X}
    (h : ∀ x ∈ Γ, Settleable R t A n {z ∈ Γ | ∀ i ∈ T, t i z = t i x}) : Settleable R t A (T.card + n) Γ := by
  classical
  obtain rfl | hΓ := Γ.eq_empty_or_nonempty
  · exact ⟨.done (Classical.arbitrary Y), trivial, fun _ h => h.elim⟩
  induction T using Finset.induction_on generalizing Γ with
  | empty =>
    obtain ⟨x, hx⟩ := hΓ
    exact settleable_mono R t subset_rfl (by simp) (fun z hz => And.intro hz (by simp)) (h x hx)
  | insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_right_comm, settleable_succ_iff]
    refine .inr ⟨i, hT (by simp), fun o => ?_⟩
    obtain he | hne := (cell t Γ i o).eq_empty_or_nonempty
    · rw [he]; exact ⟨.done (Classical.arbitrary Y), trivial, fun _ h => h.elim⟩
    refine ih ((Finset.coe_subset.2 (Finset.subset_insert i T)).trans hT) (fun x hx => ?_) hne
    refine settleable_mono R t subset_rfl le_rfl ?_ (h x hx.1)
    rintro z ⟨⟨hz, ho⟩, hv⟩
    exact ⟨hz, Finset.forall_mem_insert _ _ _ |>.2 ⟨ho.trans hx.2.symm, hv⟩⟩

/-- Agreeing with `x` on `T` fixes the value of `f`. -/
def Certifies (f : (ι → O) → Bool) (T : Finset ι) (x : ι → O) : Prop := ∀ z, (∀ i ∈ T, z i = x i) → f z = f x

theorem settleable_mul_of_certificates {f : (ι → O) → Bool} {a b : ℕ}
    (ha : ∀ x, f x = false → ∃ T : Finset ι, T.card ≤ a ∧ Certifies f T x)
    (hb : ∀ x, f x = true → ∃ T : Finset ι, T.card ≤ b ∧ Certifies f T x) :
    Settleable (fun x y => f x = y) (fun i (x : ι → O) => x i) Set.univ (b * a) Set.univ := by
  classical
  have key : ∀ (m : ℕ) (U : Finset ι) (v : ι → O),
      (∀ x, (∀ i ∈ U, x i = v i) → f x = true → ∃ T : Finset ι, (T \ U).card ≤ m ∧ Certifies f T x) →
      Settleable (fun x y => f x = y) (fun i (x : ι → O) => x i) Set.univ (m * a) {x | ∀ i ∈ U, x i = v i} := by
    intro m
    induction m with
    | zero =>
      intro U v h
      rw [Nat.zero_mul, settleable_zero_iff]
      by_cases hx : ∃ x, (∀ i ∈ U, x i = v i) ∧ f x = true
      · obtain ⟨x, hx, hf⟩ := hx
        obtain ⟨T, hT, hc⟩ := h x hx hf
        have hT := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hT))
        exact ⟨true, fun z hz => (hc z fun i hi => (hz i (hT hi)).trans (hx i (hT hi)).symm).trans hf⟩
      · exact ⟨false, fun z hz => Bool.eq_false_iff.2 fun hf => hx ⟨z, hz, hf⟩⟩
    | succ m ih =>
      intro U v h
      by_cases hx : ∃ x, (∀ i ∈ U, x i = v i) ∧ f x = false
      swap
      · refine settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
          ((settleable_zero_iff ..).2 ⟨true, fun z hz => ?_⟩)
        exact (Bool.not_eq_false _).mp fun hf => hx ⟨z, hz, hf⟩
      obtain ⟨x₀, hx₀, hf₀⟩ := hx
      obtain ⟨T₀, hT₀, hc₀⟩ := ha x₀ hf₀
      refine settleable_mono _ _ subset_rfl (by rw [Nat.succ_mul, Nat.add_comm]; gcongr) subset_rfl
        (settleable_card_add_of_cells (n := m * a) T₀ (Set.subset_univ _) fun x₁ hx₁ => ?_)
      refine settleable_mono _ _ subset_rfl le_rfl ?_ (ih (U ∪ T₀) x₁ fun x hx hf => ?_)
      · rintro z ⟨hz, hz₀⟩ i hi
        obtain hi | hi := Finset.mem_union.1 hi
        exacts [(hz i hi).trans (hx₁ i hi).symm, hz₀ i hi]
      have hxU : ∀ i ∈ U, x i = v i := fun i hi => (hx i (Finset.mem_union_left _ hi)).trans (hx₁ i hi)
      obtain ⟨T, hT, hc⟩ := h x hxU hf
      refine ⟨T, Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card ?_) hT), hc⟩
      refine ⟨Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left, fun hsub => ?_⟩
      -- otherwise the two certificates agree with one string
      let y : ι → O := fun i => if i ∈ T₀ then x₀ i else x i
      have h0 := hc₀ y fun i hi => by simp [y, hi]
      have h1 := hc y fun i hi => by
        by_cases hi₀ : i ∈ T₀
        · have hiU : i ∈ U := by
            by_contra hU
            exact (Finset.mem_sdiff.1 (hsub (Finset.mem_sdiff.2 ⟨hi, hU⟩))).2 (Finset.mem_union_right _ hi₀)
          simp only [y, hi₀, if_true, hx₀ i hiU, hxU i hiU]
        · simp [y, hi₀]
      rw [h0, hf₀, hf] at h1
      cases h1
  have := key b ∅
  obtain hO | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (ι → O)
  · exact ⟨.done true, trivial, fun x => hO.elim x⟩
  · refine settleable_mono _ _ subset_rfl le_rfl (fun x _ => by simp) (this v fun x _ hf => ?_)
    obtain ⟨T, hT, hc⟩ := hb x hf
    exact ⟨T, by simpa using hT, hc⟩

variable [Finite ι]

/-- `x` with the values on `B` reversed. -/
private noncomputable def reverse (B : Set ι) (x : ι → Bool) (i : ι) : Bool :=
  open Classical in if i ∈ B then !x i else x i

theorem exists_certificate_card_le_sq {f : (ι → Bool) → Bool} {b : ℕ}
    (h : ∀ x B xs, ¬ BlockCert (fun x y => f x = y) (fun i (x : ι → Bool) => x i) Set.univ b Set.univ x B xs)
    (x : ι → Bool) : ∃ T : Finset ι, T.card ≤ b ^ 2 ∧ Certifies f T x := by
  classical
  have := Fintype.ofFinite ι
  -- a disjoint family of sensitive blocks has at most `b` members
  have bound (x : ι → Bool) (F : Finset (Set ι)) (hd : (F : Set (Set ι)).PairwiseDisjoint id)
      (hF : ∀ B ∈ F, f (reverse B x) ≠ f x) : F.card ≤ b := by
    by_contra! hc
    obtain ⟨e⟩ : Nonempty (Fin (b + 1) ↪ F) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
    refine h x (fun j => e j) (fun j => reverse (e j) x) ⟨trivial, fun j k hjk => ?_, fun _ => Set.subset_univ _,
      fun _ => trivial, fun j i hi => if_neg hi.2, fun j y hy => hF _ (e j).2 (hy.2.trans hy.1.symm)⟩
    exact hd (e j).2 (e k).2 fun he => hjk (e.injective (Subtype.ext he))
  -- a least sensitive block has at most `b` members
  have small {B : Set ι} (hB : Minimal (fun B => f (reverse B x) ≠ f x) B) : B.toFinset.card ≤ b := by
    have := bound (reverse B x) (B.toFinset.map ⟨fun i => {i}, Set.singleton_injective⟩) ?_ ?_
    · simpa using this
    · intro s hs t ht hst
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hs ht
      obtain ⟨i, -, rfl⟩ := hs
      obtain ⟨j, -, rfl⟩ := ht
      exact Set.disjoint_singleton.2 fun e => hst (by rw [e])
    · simp only [Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk, forall_exists_index, and_imp]
      rintro _ i hi rfl
      have e : reverse {i} (reverse B x) = reverse (B \ {i}) x := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [reverse, hi]
        · simp [reverse, hj]
      have := hB.not_prop_of_lt (show B \ {i} < B from Set.sdiff_singleton_ssubset.2 hi)
      rw [not_not] at this
      rw [e, this]
      exact hB.1.symm
  -- a largest disjoint family of least sensitive blocks
  let P (F : Finset (Set ι)) : Prop :=
    (F : Set (Set ι)).PairwiseDisjoint id ∧ ∀ B ∈ F, Minimal (fun B => f (reverse B x) ≠ f x) B
  obtain ⟨F, hF⟩ := (Set.toFinite {F | P F}).exists_maximal ⟨∅, by simp [P]⟩
  refine ⟨F.biUnion fun B => B.toFinset, ?_, fun z hz => ?_⟩
  · rw [sq]
    exact (Finset.card_biUnion_le_card_mul _ _ _ fun B hB => small (hF.1.2 B hB)).trans
      (Nat.mul_le_mul_right _ (bound x F hF.1.1 fun B hB => (hF.1.2 B hB).1))
  by_contra hne
  have hz' : f (reverse {i | z i ≠ x i} x) ≠ f x := by
    convert hne using 3
    funext i
    by_cases hi : z i = x i
    · simp [reverse, hi]
    · simp [reverse, Bool.eq_not.2 hi]
  obtain ⟨B, hBz, hB⟩ := (Set.toFinite {B | f (reverse B x) ≠ f x}).exists_le_minimal hz'
  have hdis : ∀ B' ∈ F, Disjoint B B' := fun B' hB' => Set.disjoint_left.2 fun i hi hi' =>
    hBz hi (hz i (Finset.mem_biUnion.2 ⟨B', hB', by simpa using hi'⟩))
  have hBF : B ∈ F := hF.2 (y := insert B F) ⟨by
    rw [Finset.coe_insert]
    exact hF.1.1.insert fun B' hB' _ => hdis B' hB', Finset.forall_mem_insert _ _ _ |>.2 ⟨hB, hF.1.2⟩⟩
    (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  have : B = ∅ := disjoint_self.1 (hdis B hBF)
  refine hB.1 (congrArg f ?_)
  subst this
  funext i; simp [reverse]

theorem settleable_cube_of_blockCert {f : (ι → Bool) → Bool} {b : ℕ}
    (h : ∀ x B xs, ¬ BlockCert (fun x y => f x = y) (fun i (x : ι → Bool) => x i) Set.univ b Set.univ x B xs) :
    Settleable (fun x y => f x = y) (fun i (x : ι → Bool) => x i) Set.univ (b ^ 3) Set.univ := by
  classical
  -- `k` disjoint blocks inside `U` stand against every string of value `false`
  have key : ∀ (m k : ℕ) (U : Finset ι) (v : ι → Bool), m + k = b →
      (∀ x, (∀ i ∈ U, x i = v i) → f x = false → ∃ (B : Fin k → Set ι) (xs : Fin k → ι → Bool),
        (Pairwise fun i j => Disjoint (B i) (B j)) ∧ (∀ j, B j ⊆ U) ∧ (∀ j, ∀ i ∉ B j, xs j i = x i) ∧
          ∀ j, f (xs j) = true) →
      Settleable (fun x y => f x = y) (fun i (x : ι → Bool) => x i) Set.univ (m * b ^ 2) {x | ∀ i ∈ U, x i = v i} := by
    intro m
    induction m with
    | zero =>
      intro k U v hk h'
      obtain rfl : k = b := by omega
      rw [Nat.zero_mul, settleable_zero_iff]
      by_contra hno
      have h1 (y : Bool) : ∃ x, (∀ i ∈ U, x i = v i) ∧ f x = !y := by
        by_contra! hc
        exact hno ⟨y, fun x hx => by simpa using hc x hx⟩
      obtain ⟨x, hx, hf⟩ := h1 true
      obtain ⟨z, hz, hfz⟩ := h1 false
      obtain ⟨B, xs, hd, hU, ha, ht⟩ := h' x hx hf
      refine h x (Fin.cons {i | z i ≠ x i} B) (Fin.cons z xs) ⟨trivial, ?_, fun _ => Set.subset_univ _,
        fun _ => trivial, fun j => ?_, fun j => ?_⟩
      · have h0 (j) : Disjoint {i | z i ≠ x i} (B j) := Set.disjoint_left.2 fun i hi hj =>
          hi ((hz i (hU j hj)).trans (hx i (hU j hj)).symm)
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
        · exact (hij rfl).elim
        · exact h0 j
        · exact (h0 i).symm
        · exact hd fun e => hij (congrArg Fin.succ e)
      · refine Fin.cases (fun i hi => ?_) (fun j i hi => ha j i hi.2) j
        simpa using hi.2
      · refine Fin.cases ?_ (fun j => ?_) j
        · rintro y ⟨h1, h2⟩; simp [← h1, hf, hfz] at h2
        · rintro y ⟨h1, h2⟩; simp [← h1, hf, ht] at h2
    | succ m ih =>
      intro k U v hk h'
      by_cases hx : ∃ x, (∀ i ∈ U, x i = v i) ∧ f x = true
      swap
      · refine settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
          ((settleable_zero_iff ..).2 ⟨false, fun z hz => ?_⟩)
        exact Bool.eq_false_iff.2 fun hf => hx ⟨z, hz, hf⟩
      obtain ⟨x₀, hx₀, hf₀⟩ := hx
      obtain ⟨T₀, hT₀, hc₀⟩ := exists_certificate_card_le_sq h x₀
      refine settleable_mono _ _ subset_rfl (by rw [Nat.succ_mul, Nat.add_comm]; gcongr) subset_rfl
        (settleable_card_add_of_cells (n := m * b ^ 2) T₀ (Set.subset_univ _) fun x₁ hx₁ => ?_)
      refine settleable_mono _ _ subset_rfl le_rfl ?_ (ih (k + 1) (U ∪ T₀) x₁ (by omega) fun x hx hf => ?_)
      · rintro z ⟨hz, hz₀⟩ i hi
        obtain hi | hi := Finset.mem_union.1 hi
        exacts [(hz i hi).trans (hx₁ i hi).symm, hz₀ i hi]
      have hxU : ∀ i ∈ U, x i = v i := fun i hi => (hx i (Finset.mem_union_left _ hi)).trans (hx₁ i hi)
      obtain ⟨B, xs, hd, hU, ha, ht⟩ := h' x hxU hf
      have h0 (j) : Disjoint {i | i ∈ T₀ ∧ x₀ i ≠ x i} (B j) := Set.disjoint_left.2 fun i hi hj =>
        hi.2 ((hx₀ i (hU j hj)).trans (hxU i (hU j hj)).symm)
      refine ⟨Fin.cons {i | i ∈ T₀ ∧ x₀ i ≠ x i} B, Fin.cons (fun i => if i ∈ T₀ then x₀ i else x i) xs, ?_,
        fun j => ?_, fun j => ?_, fun j => ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
        · exact (hij rfl).elim
        · exact h0 j
        · exact (h0 i).symm
        · exact hd fun e => hij (congrArg Fin.succ e)
      · refine Fin.cases (fun i hi => ?_) (fun j i hi => ?_) j
        · exact Finset.mem_coe.2 (Finset.mem_union_right _ hi.1)
        · exact Finset.mem_coe.2 (Finset.mem_union_left _ (hU j hi))
      · refine Fin.cases (fun i hi => ?_) (fun j => ha j) j
        by_cases hT : i ∈ T₀
        · have : x₀ i = x i := by by_contra hne; exact hi ⟨hT, hne⟩
          simp [hT, this]
        · simp [hT]
      · refine Fin.cases ?_ (fun j => ht j) j
        exact (hc₀ _ fun i hi => by simp [hi]).trans hf₀
  refine settleable_mono _ _ subset_rfl (by rw [pow_succ' b 2]) (fun x _ => ?_)
    (key b 0 ∅ (fun _ => false) rfl fun x _ _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩)
  simp

end Total

end Cascade.Settling.Obstructions
