import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Settling.Obstructions.BlockSensitivity

/-!
# Listing the minimal supplies by asking which supplies suffice

Every upper family of supplies is the family that suffice, beside one held test, for some two-valued demand
(`isUpperSet_iff_exists_sufficient`).  A procedure that asks "does `B` suffice?" and names the minimal sufficient
supplies of every upper family asks, on each family, about every maximal insufficient supply
(`maximal_mem_branch`).  With `m` pairs of tests and a supply sufficient when it contains a pair, there are `m` minimal
supplies and at least `2 ^ m` questions (`pairs_two_pow_le_queries`), so the number of questions is not bounded
quasi-polynomially in the number of tests and of supplies listed.  This concerns the answers to such questions
alone: the situations used here are exponentially many, and explicit tables may allow more.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Settling Settling.BlockSensitivity Family.UpperSets.Boundary

variable {ι : Type}

theorem isUpperSet_iff_exists_sufficient {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  constructor
  · intro hF
    refine ⟨{M // M ∉ F} × Bool, Set ι × Prop, Prod.snd,
      fun i x => i.elim (x.1.1, False) fun i => (∅, i ∉ x.1.1 ∧ x.2 = true), Set.ext fun B => ?_⟩
    refine Iff.trans ?_ (sufficient_partIssue_iff _).symm
    constructor
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      by_cases he : M = M'
      · subst he
        obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
        refine ⟨some i, .inr ⟨i, hi, rfl⟩, ?_⟩
        cases b <;> cases b' <;> simp_all
      · exact ⟨none, .inl rfl, by simp [he]⟩
    · intro h
      by_contra hB
      obtain ⟨_, rfl | ⟨i, hi, rfl⟩, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      · exact hne rfl
      · exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_mono (mentionSome_down fun x a => q x = a)
      (Set.union_subset_union_right _ (Set.image_mono h)) hB

/-- A procedure `σ` that names the minimal members of every upper family by asking whether single sets belong to it. -/
def ListsMinimal (σ : Strat (Set ι) Prop (Set (Set ι))) : Prop :=
  settles (fun F y => y = minimals F) (fun B (F : Set (Set ι)) => B ∈ F) σ {F | IsUpperSet F}

theorem maximal_mem_branch {σ : Strat (Set ι) Prop (Set (Set ι))} (hσ : ListsMinimal σ) {F : Set (Set ι)}
    (hF : IsUpperSet F) {M : Set ι} (hM : Maximal (· ∉ F) M) : M ∈ branch (fun B F => B ∈ F) σ F := by
  by_contra hn
  have hF' : IsUpperSet (insert M F) := by
    rintro B B' h (rfl | hB)
    · by_contra hB'
      exact hB' (.inl ((hM.2 (fun h' => hB' (.inr h')) h).antisymm h))
    · exact .inr (hF h hB)
  have hl := (leaf_eq_of_agree (fun B F => B ∈ F) σ F (insert M F) fun B hB =>
    propext (or_iff_right fun h : B = M => hn (h ▸ hB))).2
  rw [settles_leaf _ _ σ _ hσ _ hF', settles_leaf _ _ σ _ hσ _ hF] at hl
  have : M ∈ minimals (insert M F) := by
    refine ⟨.inl rfl, fun B hB h => ?_⟩
    rcases hB with rfl | hB
    exacts [le_rfl, absurd (hF h hB) hM.1]
  exact hM.1 (hl ▸ this : M ∈ minimals F).1

/-- The supplies that contain both tests of one of `m` pairs. -/
def pairs (m : ℕ) : Set (Set (Fin m × Bool)) := {B | ∃ k, ∀ b, (k, b) ∈ B}

theorem pairs_two_pow_le_queries {m : ℕ} {σ : Strat (Set (Fin m × Bool)) Prop (Set (Set (Fin m × Bool)))}
    (hσ : ListsMinimal σ) :
    (minimals (pairs m)).encard = m ∧ 2 ^ m ≤ (branch (fun B F => B ∈ F) σ (pairs m)).length := by
  classical
  constructor
  · have : minimals (pairs m) = Set.range fun k : Fin m => {p : Fin m × Bool | p.1 = k} := by
      ext B
      constructor
      · rintro ⟨⟨k, hk⟩, h⟩
        have hle : {p : Fin m × Bool | p.1 = k} ⊆ B := by rintro ⟨_, b⟩ rfl; exact hk b
        exact ⟨k, hle.antisymm (h (y := {p | p.1 = k}) ⟨k, fun _ => rfl⟩ hle)⟩
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k, fun _ => rfl⟩, ?_⟩
        rintro B ⟨l, hl⟩ h ⟨_, b⟩ rfl
        obtain rfl : l = _ := h (hl true)
        exact hl b
    rw [this, ← Set.image_univ, Function.Injective.encard_image]
    · simp
    · exact fun k l h => (Set.ext_iff.1 h (k, true)).1 rfl
  · let g (c : Fin m → Bool) : Set (Fin m × Bool) := {p | p.2 = c p.1}
    have hg (c) : g c ∈ branch (fun B F => B ∈ F) σ (pairs m) := by
      refine maximal_mem_branch hσ ?_ ⟨?_, ?_⟩
      · rintro B B' h ⟨k, hk⟩
        exact ⟨k, fun b => h (hk b)⟩
      · rintro ⟨k, hk⟩
        exact Bool.false_ne_true ((hk false).trans (hk true).symm)
      · rintro B hB h ⟨k, b⟩ hb
        by_contra hne
        refine hB ⟨k, fun b' => ?_⟩
        by_cases hb' : b' = b
        · exact hb' ▸ hb
        · exact h (show b' = c k from Bool.eq_not_of_ne hb' ▸ (Bool.eq_not_of_ne (Ne.symm hne)).symm)
    have hi : Function.Injective g := fun c d h => funext fun k => (Set.ext_iff.1 h (k, c k)).1 rfl
    calc 2 ^ m = (Finset.univ.image g).card := by simp [Finset.card_image_of_injective _ hi]
      _ ≤ (branch (fun B F => B ∈ F) σ (pairs m)).toFinset.card :=
        Finset.card_le_card fun B hB => by
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hB
          exact List.mem_toFinset.2 (hg c)
      _ ≤ _ := List.toFinset_card_le _

end Cascade.Choice.Transversal
