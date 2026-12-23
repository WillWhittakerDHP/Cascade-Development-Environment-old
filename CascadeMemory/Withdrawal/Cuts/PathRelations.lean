import CascadeMemory.TreeFamily.PairFields
import CascadeMemory.Withdrawal.Windows.DerivedWindows
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# The relations that a path of binary windows realizes

On a path `x 0, …, x n` with `n ≥ 1`, free windows on consecutive pairs realize between the two ends exactly the
relations that factor through the values of every interior coordinate (`path_realizable_iff`), that is, those that are
a union of rectangles, one for each value of the coordinate.  A single window realizes every relation; an interior
coordinate with one value leaves only rectangles.  If the values of one end embed in those of each interior coordinate,
every relation is realized (`path_realizes_all`), and then, for finitely many end values, a message from the path that
serves every partner needs a bit for each pair of them (`Cascade.Withdrawal.Windows.exists_message_iff_of_full`).
Conditions on single coordinates, such as those that branches off the path impose, can be made part of the windows and
realize nothing more; `Cascade.TreeFamily.Tree.mem_pairs_reroot` computes the relation between two nodes of a tree.

For windows on more than two coordinates the values may be tuples, one coordinate `x k` for each successive separator,
provided that the separators are disjoint from each other and from the ends.  If they overlap, the criterion fails: with
windows on `x, y` and on `x, z`, all of two values, the relation `z = y` between `(x, y)` and `z` factors through two
values and is not realized (`overlapping_windows_not_realized`).  For overlapping and cyclic families
`Cascade.Withdrawal.Windows.exists_windows_iff` tests a given relation by a choice of one configuration for each of its
pairs; a description of the realizable relations by the shape of the family, as here for paths, is open.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.TwoNode

variable {n : ℕ} {Val : Fin (n + 1) → Type}

theorem path_realizable_iff (hn : 1 ≤ n) (S : Val 0 → Val (Fin.last n) → Prop) :
    (∃ R : ∀ i : Fin n, Val i.castSucc → Val i.succ → Prop, ∀ t u, S t u ↔
      ∃ x : ∀ k, Val k, x 0 = t ∧ x (Fin.last n) = u ∧ ∀ i, R i (x i.castSucc) (x i.succ)) ↔
      ∀ k, k ≠ 0 ∧ k ≠ Fin.last n → ∃ (A : Val 0 → Val k → Prop) (B : Val k → Val (Fin.last n) → Prop),
        ∀ t u, S t u ↔ ∃ m, A t m ∧ B m u := by
  classical
  constructor
  · rintro ⟨R, hR⟩ k -
    refine ⟨fun t m => ∃ x : ∀ k, Val k, x 0 = t ∧ x k = m ∧
        ∀ i : Fin n, i.castSucc < k → R i (x i.castSucc) (x i.succ),
      fun m u => ∃ x : ∀ k, Val k, x k = m ∧ x (Fin.last n) = u ∧
        ∀ i : Fin n, k ≤ i.castSucc → R i (x i.castSucc) (x i.succ), fun t u => (hR t u).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, h₀, h₁, h⟩
      exact ⟨x k, ⟨x, h₀, rfl, fun i _ => h i⟩, x, rfl, h₁, fun i _ => h i⟩
    · rintro ⟨_, ⟨x, h₀, rfl, hx⟩, y, e, h₁, hy⟩
      have hz (j : Fin (n + 1)) (hj : k ≤ j) : (if j ≤ k then x j else y j) = y j := by
        split_ifs with h
        · obtain rfl := le_antisymm h hj
          exact e.symm
        · rfl
      refine ⟨fun j => if j ≤ k then x j else y j, by simpa using h₀, (hz _ (Fin.le_last k)).trans h₁, fun i => ?_⟩
      by_cases h : i.castSucc < k
      · simpa only [if_pos h.le, if_pos (Fin.castSucc_lt_iff_succ_le.1 h)] using hx i h
      · have h := not_lt.1 h
        simpa only [hz _ h, hz _ (h.trans i.castSucc_lt_succ.le)] using hy i h
  · intro h
    obtain ⟨M, A, B, hS, ⟨e⟩⟩ : ∃ (M : Type) (A : Val 0 → M → Prop) (B : M → Val (Fin.last n) → Prop),
        (∀ t u, S t u ↔ ∃ m, A t m ∧ B m u) ∧ Nonempty (∀ k : {k // k ≠ 0 ∧ k ≠ Fin.last n}, M ↪ Val k) := by
      cases isEmpty_or_nonempty {k // k ≠ 0 ∧ k ≠ Fin.last n}
      · exact ⟨{p : Val 0 × Val (Fin.last n) // S p.1 p.2}, fun t m => m.1.1 = t, fun m u => m.1.2 = u,
          fun t u => ⟨fun h => ⟨⟨(t, u), h⟩, rfl, rfl⟩, by rintro ⟨m, rfl, rfl⟩; exact m.2⟩, ⟨isEmptyElim⟩⟩
      · obtain ⟨i, he⟩ := Function.Embedding.min_injective fun k : {k // k ≠ 0 ∧ k ≠ Fin.last n} => Val k
        obtain ⟨A, B, hS⟩ := h i i.2
        exact ⟨_, A, B, hS, he⟩
    let P (k : Fin (n + 1)) (v : Val k) (m : M) : Prop :=
      (∀ h : k = 0, A (h ▸ v) m) ∧ (∀ h : k = Fin.last n, B m (h ▸ v)) ∧ ∀ h, v = e ⟨k, h⟩ m
    refine ⟨fun i v w => ∃ m, P _ v m ∧ P _ w m, fun t u => (hS t u).trans ⟨?_, ?_⟩⟩
    · rintro ⟨m, hA, hB⟩
      have hx (k) : ∃ v, P k v m ∧ (∀ h : k = 0, h ▸ v = t) ∧ ∀ h : k = Fin.last n, h ▸ v = u := by
        have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
        by_cases h : k = 0
        · subst h
          exact ⟨t, ⟨fun _ => hA, fun h => absurd h h0, fun h => absurd rfl h.1⟩, fun _ => rfl, fun h => absurd h h0⟩
        by_cases h' : k = Fin.last n
        · subst h'
          exact ⟨u, ⟨fun h' => absurd h' h, fun _ => hB, fun h => absurd rfl h.2⟩, fun h' => absurd h' h, fun _ => rfl⟩
        exact ⟨e ⟨k, h, h'⟩ m, ⟨fun g => absurd g h, fun g => absurd g h', fun _ => rfl⟩, fun g => absurd g h,
          fun g => absurd g h'⟩
      choose x hx h₀ h₁ using hx
      exact ⟨x, h₀ 0 rfl, h₁ _ rfl, fun i => ⟨m, hx _, hx _⟩⟩
    · rintro ⟨x, rfl, rfl, hx⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      choose m hm using hx
      have const (i) : m i = m 0 := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih =>
          have hi : i.succ.castSucc ≠ 0 ∧ i.succ.castSucc ≠ Fin.last (n + 1) := by
            simp [Fin.ext_iff]; omega
          exact ((e ⟨_, hi⟩).injective (((hm i.succ).1.2.2 hi).symm.trans ((hm i.castSucc).2.2.2 hi))).trans ih
      exact ⟨m 0, (hm 0).1.1 rfl, const (Fin.last n) ▸ (hm (Fin.last n)).2.2.1 rfl⟩

theorem path_realizes_all (hn : 1 ≤ n)
    (h : ∀ k, k ≠ 0 ∧ k ≠ Fin.last n → Nonempty (Val 0 ↪ Val k) ∨ Nonempty (Val (Fin.last n) ↪ Val k))
    (S : Val 0 → Val (Fin.last n) → Prop) :
    ∃ R : ∀ i : Fin n, Val i.castSucc → Val i.succ → Prop, ∀ t u, S t u ↔
      ∃ x : ∀ k, Val k, x 0 = t ∧ x (Fin.last n) = u ∧ ∀ i, R i (x i.castSucc) (x i.succ) := by
  refine (path_realizable_iff hn S).2 fun k hk => ?_
  obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := h k hk
  · exact ⟨fun t m => e t = m, fun m u => ∃ t, e t = m ∧ S t u, by simp⟩
  · exact ⟨fun t m => ∃ u, e u = m ∧ S t u, fun m u => e u = m, by simp⟩

theorem overlapping_windows_not_realized :
    ¬ ∃ R R' : Bool → Bool → Prop, ∀ x y z, z = y ↔ R x y ∧ R' x z := by
  rintro ⟨R, R', h⟩
  exact Bool.false_ne_true ((h true true false).2 ⟨((h _ _ _).1 rfl).1, ((h _ _ _).1 rfl).2⟩)

end Cascade.Withdrawal.Cuts.TwoNode
