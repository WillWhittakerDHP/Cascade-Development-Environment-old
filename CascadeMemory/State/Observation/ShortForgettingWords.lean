import Mathlib.Data.Set.Card
import Mathlib.Data.List.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A short word that forgets the beginning

Letters act by arbitrary maps on finitely many states.  If every two beginnings are led to one state by some word, one
word of length at most the cube of the number of states leads all of them to one (`exists_forgetting_word_le_cube`).
Merging one pair takes no more letters than there are pairs, and every merging leaves fewer possible states.
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

variable {S A : Type}

private abbrev go (act : A → S → S) (w : List A) (s : S) : S := w.foldl (fun z a => act a z) s

private theorem exists_short_merging [Finite S] (act : A → S → S) {s s' : S} (h : ∃ w, go act w s = go act w s') :
    ∃ w : List A, w.length ≤ Nat.card S * Nat.card S ∧ go act w s = go act w s' := by
  classical
  have h' : ∃ n, ∃ w : List A, w.length = n ∧ go act w s = go act w s' := h.elim fun w hw => ⟨_, w, rfl, hw⟩
  obtain ⟨w, hl, hw⟩ := Nat.find_spec h'
  have hmin (u : List A) (hu : go act u s = go act u s') : w.length ≤ u.length := hl ▸ Nat.find_min' h' ⟨u, rfl, hu⟩
  let g (i : Fin w.length) : S × S := (go act (w.take i) s, go act (w.take i) s')
  have key (i j : Fin w.length) (hij : i < j) : g i ≠ g j := by
    intro hg
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    simp only [g] at h1 h2
    have := hmin (w.take i ++ w.drop j) (by
      rw [go, go, List.foldl_append, List.foldl_append]
      change go act (w.drop j) (go act (w.take i) s) = go act (w.drop j) (go act (w.take i) s')
      rw [h1, h2, go, go, go, go, ← List.foldl_append, ← List.foldl_append, List.take_append_drop]
      exact hw)
    have hj := j.2
    have hij : (i : ℕ) < j := hij
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega
  have inj : Function.Injective g := fun i j hg => by
    rcases lt_trichotomy i j with h | h | h
    exacts [(key i j h hg).elim, h, (key j i h hg.symm).elim]
  refine ⟨w, ?_, hw⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective g inj

theorem exists_forgetting_word_le_cube [Finite S] (act : A → S → S)
    (h : ∀ s s', ∃ w : List A, w.foldl (fun z a => act a z) s = w.foldl (fun z a => act a z) s') :
    ∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧
      ∀ s s', w.foldl (fun z a => act a z) s = w.foldl (fun z a => act a z) s' := by
  have key : ∀ (m : ℕ) (T : Set S), T.ncard ≤ m + 1 →
      ∃ w : List A, w.length ≤ m * (Nat.card S * Nat.card S) ∧ ∀ s ∈ T, ∀ s' ∈ T, go act w s = go act w s' := by
    intro m
    induction m with
    | zero => exact fun T hT => ⟨[], by simp, (Set.ncard_le_one (Set.toFinite T)).1 hT⟩
    | succ m ih =>
      intro T hT
      by_cases hs : ∀ s ∈ T, ∀ s' ∈ T, s = s'
      · exact ⟨[], by simp, hs⟩
      push Not at hs
      obtain ⟨s, hs, s', hs', hne⟩ := hs
      obtain ⟨v, hv, hm⟩ := exists_short_merging act (h s s')
      have hlt : (go act v '' T).ncard < T.ncard := lt_of_le_of_ne (Set.ncard_image_le (Set.toFinite T)) fun e =>
        hne ((Set.ncard_image_iff (Set.toFinite T)).1 e hs hs' hm)
      obtain ⟨w, hw, hT'⟩ := ih (go act v '' T) (by omega)
      refine ⟨v ++ w, ?_, fun a ha b hb => ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · rw [go, go, List.foldl_append, List.foldl_append]
        exact hT' _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨w, hw, hT⟩ := key (Nat.card S) Set.univ (by rw [Set.ncard_univ]; omega)
  exact ⟨w, hw.trans (le_of_eq (by rw [pow_succ, pow_two, mul_assoc])), fun s s' => hT s trivial s' trivial⟩

end Cascade.State.Observation.ResetWords
