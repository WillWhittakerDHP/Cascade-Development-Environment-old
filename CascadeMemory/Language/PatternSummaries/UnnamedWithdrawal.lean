import Mathlib
import CascadeMemory.Inquiry.Wanted

/-!
# Withdrawals that name only a pattern

Constituents may rest on several others, jointly or as alternatives.  A withdrawal that names only a pattern takes away
some constituent of that pattern, with all that falls with it, so a word of patterns has several possible outcomes.

* Which patterns can remain after each word determines how many constituents have each pattern
  (`pattern_can_remain_iff`), so the counts per pattern are necessary here too.
* The outcomes possible after each word, described by the patterns that remain, do not determine the dependence up to
  isomorphism (`outcomes_not_dependence`).

The least congruence for such withdrawals therefore lies between the counts and the dependence up to isomorphism, and
differs from the latter.  If the patterns are seen after each step it is open whether they determine the dependence
(`stepwise_futures_determine_dependence`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.UnnamedWithdrawal

variable {P A : Type} [DecidableEq P] [DecidableEq A]

/-- What can remain of `S` after a word of patterns.  `drop S x` is what remains when `x` is withdrawn, and a pattern no
constituent has is passed over. -/
def outcomes (drop : Finset P → P → Finset P) (ℓ : P → A) : List A → Finset P → Finset (Finset P)
  | [], S => {S}
  | T :: w, S => if ∃ x ∈ S, ℓ x = T then (S.filter (ℓ · = T)).biUnion fun x => outcomes drop ℓ w (drop S x)
      else outcomes drop ℓ w S

/-- `hr` says that dependence has no cycle: what falls with `x` ranks above it, whether it rests on `x` together with
others or has lost its last alternative. -/
theorem pattern_can_remain_iff (drop : Finset P → P → Finset P) (ℓ : P → A) (hd : ∀ S x, drop S x ⊆ S.erase x)
    (r : P → ℕ) (hr : ∀ S, ∀ x ∈ S, ∀ y ∈ S.erase x, y ∉ drop S x → r x < r y) (T : A) (k : ℕ) (S : Finset P) :
    (∃ S' ∈ outcomes drop ℓ (.replicate k T) S, ∃ x ∈ S', ℓ x = T) ↔ k < (S.filter (ℓ · = T)).card := by
  induction k generalizing S with
  | zero => simp [outcomes, Finset.card_pos, Finset.filter_nonempty_iff]
  | succ k ih =>
    rw [List.replicate_succ, outcomes]
    split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨S', ⟨x, ⟨hx, hT⟩, hS'⟩, h'⟩
        refine Nat.lt_of_le_of_lt ((ih _).1 ⟨S', hS', h'⟩) (Finset.card_lt_card ?_)
        exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset_filter _ ((hd S x).trans (Finset.erase_subset _ _)),
          fun e => Finset.notMem_erase x S (hd S x (Finset.mem_filter.1 (e ▸ Finset.mem_filter.2 ⟨hx, hT⟩)).1)⟩
      · intro hk
        -- withdraw a constituent of pattern `T` of greatest rank: no other of that pattern falls with it
        obtain ⟨x, hx, hmax⟩ := (S.filter (ℓ · = T)).exists_max_image r (Finset.card_pos.1 (by omega))
        have e : (S.filter (ℓ · = T)).erase x ⊆ (drop S x).filter (ℓ · = T) := fun y hy => by
          simp only [Finset.mem_erase, Finset.mem_filter] at hy hx hmax ⊢
          refine ⟨by_contra fun hn => ?_, hy.2.2⟩
          exact (hr S x hx.1 y (Finset.mem_erase.2 ⟨hy.1, hy.2.1⟩) hn).not_ge (hmax y hy.2)
        have := Finset.card_le_card e
        rw [Finset.card_erase_of_mem hx] at this
        obtain ⟨S', hS', h'⟩ := (ih (drop S x)).2 (by omega)
        exact ⟨S', ⟨x, Finset.mem_filter.1 hx, hS'⟩, h'⟩
    · have : S.filter (ℓ · = T) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx e => h ⟨x, hx, e⟩
      have := (ih S).not.2 (by simp [this])
      simp_all

/-- What remains when `x` falls with all that rests on it, directly or not: `le x y` says that `y` rests on `x`. -/
def dropAbove (le : P → P → Prop) [DecidableRel le] (S : Finset P) (x : P) : Finset P := S.filter (¬ le x ·)

/-- One constituent resting on two others jointly; or one resting on a second, beside an independent third. -/
def joint : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ y = 2
def beside : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ x = 0 ∧ y = 1

instance : DecidableRel joint := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel beside := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- All three constituents have one pattern, so the patterns that remain are described by their number. -/
theorem outcomes_not_dependence :
    (∀ w : List Unit, (outcomes (dropAbove joint) (fun _ => ()) w .univ).image Finset.card =
      (outcomes (dropAbove beside) (fun _ => ()) w .univ).image Finset.card) ∧ IsEmpty (joint ≃r beside) := by
  -- a word at least as long as `S` leaves nothing
  have long (le : Fin 3 → Fin 3 → Prop) [DecidableRel le] (hle : ∀ x, le x x) (w : List Unit) (S : Finset (Fin 3))
      (h : S.card ≤ w.length) : outcomes (dropAbove le) (fun _ => ()) w S = {∅} := by
    induction w generalizing S with
    | nil => simpa [outcomes] using h
    | cons _ w ih =>
      rw [outcomes]
      split_ifs with hS
      · have (x) (hx : x ∈ S) : outcomes (dropAbove le) (fun _ => ()) w (dropAbove le S x) = {∅} := by
          refine ih _ (Nat.le_of_lt_succ ((Finset.card_lt_card ?_).trans_le h))
          exact Finset.filter_ssubset.2 ⟨x, hx, by simp [hle]⟩
        obtain ⟨x, hx, -⟩ := hS
        ext S'
        simp only [Finset.mem_biUnion, Finset.mem_filter, and_true]
        exact ⟨fun ⟨x, hx, h⟩ => this x hx ▸ h, fun h => ⟨x, hx, this x hx ▸ h⟩⟩
      · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hS ⟨x, hx, rfl⟩
        exact ih S (by simp [this])
  refine ⟨fun w => ?_, ⟨fun e => ?_⟩⟩
  · match w with
    | [] => rfl
    | [_] | [_, _] => decide +revert
    | _ :: _ :: _ :: w => rw [long joint (by decide) _ _ (by simp), long beside (by decide) _ _ (by simp)]
  · have h : ∀ a b c, beside a c → beside b c → a ≠ c → b ≠ c → a = b := by decide
    have := h (e 0) (e 1) (e 2) (e.map_rel_iff.2 (by decide)) (e.map_rel_iff.2 (by decide))
    simp at this

/-- Two finite descriptions with a dependence that is a partial order, constituents falling with any they rest on, look
alike for `n` steps if their patterns agree with multiplicity and each withdrawal in one is answered in the other by one
of the same pattern after which they look alike for the remaining steps. -/
def AlikeFor {P Q : Type} [DecidableEq P] [DecidableEq Q] (le : P → P → Prop) (le' : Q → Q → Prop) [DecidableRel le]
    [DecidableRel le'] (ℓ : P → A) (ℓ' : Q → A) : ℕ → Finset P → Finset Q → Prop
  | 0, S, S' => S.val.map ℓ = S'.val.map ℓ'
  | n + 1, S, S' => S.val.map ℓ = S'.val.map ℓ' ∧
      (∀ x ∈ S, ∃ y ∈ S', ℓ x = ℓ' y ∧ AlikeFor le le' ℓ ℓ' n (dropAbove le S x) (dropAbove le' S' y)) ∧
      ∀ y ∈ S', ∃ x ∈ S, ℓ x = ℓ' y ∧ AlikeFor le le' ℓ ℓ' n (dropAbove le S x) (dropAbove le' S' y)

open Classical in
/-- If the patterns that remain are seen after every withdrawal, finite descriptions that look alike for ever have
isomorphic dependence.  A computer search found no counterexample with one pattern and at most six constituents, two
patterns and at most five, or three patterns and at most four. -/
def stepwise_futures_determine_dependence : Cascade.Wanted := ⟨∀ (P Q A : Type) [Fintype P] [Fintype Q] [PartialOrder P]
    [PartialOrder Q] (ℓ : P → A) (ℓ' : Q → A), (∀ n, AlikeFor (· ≤ ·) (· ≤ ·) ℓ ℓ' n .univ .univ) →
      ∃ e : P ≃o Q, ∀ x, ℓ' (e x) = ℓ x⟩

end Cascade.Language.PatternSummaries.UnnamedWithdrawal
