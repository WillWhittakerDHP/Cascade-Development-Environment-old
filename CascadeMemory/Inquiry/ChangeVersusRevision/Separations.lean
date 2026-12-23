import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Views.Separation
import CascadeMemory.Inquiry.ChangeVersusRevision.Characterizations
import Mathlib.Data.Set.Card

/-!
# Boolean views, and recovery of the past from the present

* No Boolean reading "is the subject in condition `k`?" is injective when there are three or more conditions
  (`intended_not_injective`), and to separate the attributions within a finite set `S` of three or more takes at least
  `|S|` Boolean views (`bool_separates_card`).
* Under a fixed law the present determines the past exactly when the law is backward-deterministic
  (`present_injective_iff`).
* Both history attributions of `Examples.BookTable.present_forgets_past` are lawful under `onlyBook`, since the identity
  law is contained in it.  So that example is already an instance of the failure in `present_sufficient_iff` for one
  fixed law (`Examples.BookTable.present_forgets_past_fixed_law`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

theorem intended_not_injective {W : Type} [DecidableEq W] (a b c : W) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : W) : ¬ Function.Injective (fun w : W => decide (w = k)) := by
  intro hk
  by_cases ha : a = k
  · subst ha
    exact hbc (hk (by simp [Ne.symm hab, Ne.symm hac]))
  · by_cases hb : b = k
    · subst hb
      exact hac (hk (by simp [hab, Ne.symm hbc]))
    · exact hab (hk (by simp [ha, hb]))

/-- A Boolean view isolates at most one point of a set with at least three points. -/
theorem bool_isolates_unique {W ι : Type} (S : Set W) (v : ι → W → Bool) (h3 : 2 < S.ncard)
    (i : ι) (x y : W) (hx : x ∈ S) (hy : y ∈ S)
    (hix : ∀ w' ∈ S, v i w' = v i x → w' = x) (hiy : ∀ w' ∈ S, v i w' = v i y → w' = y) :
    x = y := by
  by_contra hxy
  have hvxy : v i x ≠ v i y := fun e => hxy (hiy x hx e)
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {x, y} := fun z hz => by
      by_cases e : z = x
      · exact Or.inl e
      · exact Or.inr (hno z hz e)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({x, y} : Set W).ncard ≤ 2 := by
      have := Set.ncard_insert_le x ({y} : Set W)
      rw [Set.ncard_singleton] at this
      exact this
    omega
  rcases Bool.eq_false_or_eq_true (v i z) with hz1 | hz1 <;>
  rcases Bool.eq_false_or_eq_true (v i x) with hx1 | hx1 <;>
  rcases Bool.eq_false_or_eq_true (v i y) with hy1 | hy1 <;>
  first
  | exact hvxy (hx1.trans hy1.symm)
  | exact hzx (hix z hz (hz1.trans hx1.symm))
  | exact hzy (hiy z hz (hz1.trans hy1.symm))

theorem bool_separates_card {W ι : Type} [Finite ι] (S : Set W) (v : ι → W → Bool)
    (h3 : 2 < S.ncard) (h : Separates S (L := fun _ => Bool) v) : S.ncard ≤ Nat.card ι := by
  have hiso := (separates_iff_isolating (L := fun _ => Bool) S v).mp h
  choose c hc using hiso
  have hinj : Function.Injective (fun w : S => c w.1 w.2) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    simp only at e
    have hy' := hc y hy
    rw [← e] at hy'
    exact Subtype.ext (bool_isolates_unique S v h3 (c x hx) x y hx hy (hc x hx) hy')
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

end Cascade.Organization.Views

namespace Cascade.Inquiry.ChangeVersusRevision

/-- With `present_sufficient_iff`: under a fixed law, the present determines the effect of every ground about the past
iff it determines the past. -/
theorem present_injective_iff {W : Type} (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' → H = H') ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w v w' hw hv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have := h {(w, w')} {(v, w')} (by simpa [lawful] using hw) (by simpa [lawful] using hv) hp
    have hm : ((w, w') : W × W) ∈ ({(v, w')} : Set (W × W)) := this ▸ rfl
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hm.1
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        H ⊆ H' := by
      rintro H H' hH hH' hp ⟨w, w'⟩ hwH
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e : w = v := hb w v _ (hH hwH) (hH' hvH)
      subst e
      exact hvH
    intro H H' hH hH' hp
    exact Set.Subset.antisymm (key H H' hH hH' hp) (key H' H hH' hH hp.symm)

end Cascade.Inquiry.ChangeVersusRevision

namespace Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable

theorem H₁_lawful : H₁ ⊆ lawful onlyBook := fun _ h => h.1.1

theorem H₂_lawful : H₂ ⊆ lawful onlyBook := by
  rintro ⟨w, w'⟩ ⟨h, -⟩
  simp only [lawful, Set.mem_ofPred_eq] at h ⊢
  subst h; rfl

theorem present_forgets_past_fixed_law :
    H₁ ⊆ lawful onlyBook ∧ H₂ ⊆ lawful onlyBook ∧ present H₁ = present H₂ ∧
      present (H₁ ∩ before bookOn) ≠ present (H₂ ∩ before bookOn) := by
  refine ⟨H₁_lawful, H₂_lawful, same_present, ?_⟩
  rw [present_forgets_past.1, present_forgets_past.2]
  intro h
  have : ((true, true) : C) ∈ ({(true, false)} : Set C) := by rw [h]; simp
  simp at this

end Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable
