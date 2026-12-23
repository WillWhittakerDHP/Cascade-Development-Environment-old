import CascadeMemory.Withdrawal.FollowUps.CompleteCatalogues

/-!
# Interchangeable replies under other edits

For any repertoire of edits `i`, each giving a family and a follow-up `Q i` that may change with the edit, as when a
corrected reply is read again, two replies have the same verdicts after every edit iff the same edits give Yes and the
same edits give No.  If withdrawals may follow the edit, they are interchangeable iff their Yes and No grounds agree in
each edited setting, whatever the edit does to the situations or the other entries' conditions (`interch_iff_grounds`
with `Q i`); the verdict after the edit alone is the case of the empty catalogue, with the edited family as base.

Two repertoires with `Q` fixed have a kernel of their own.  Corrections of content or of a law can be written as
withdrawals by listing every version of every entry and allowing only some sets of versions, for instance those with at
most one version of each premise, or those all read under one law, so that a changed law changes several conditions at
once.  If the allowed sets are finite and closed under withdrawal, replies are interchangeable exactly when the
supports among them agree, for the follow-up and for its negation.  If the edits add no new situations and can cut the
family down to any single one of the base, replies are interchangeable exactly when their follow-ups agree at each
situation of the base.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

variable {M A P : Type}

theorem allowed_interch_iff_supports {base : Set M} {prem : P → M → Prop} {Q : A → M → Prop}
    {𝒮 : Set (Set P)} (h𝒮 : IsLowerSet 𝒮) (hf : ∀ S ∈ 𝒮, S.Finite) (a b : A) :
    (∀ S ∈ 𝒮, verdict (Q a) (fam base prem S) = verdict (Q b) (fam base prem S)) ↔
      ∀ S ∈ 𝒮, (IsSupport base prem (Q a) {False} S S ↔ IsSupport base prem (Q b) {False} S S) ∧
        (IsSupport base prem (fun m => ¬ Q a m) {False} S S ↔
          IsSupport base prem (fun m => ¬ Q b m) {False} S S) := by
  have key (C : Set P) (hC : C ∈ 𝒮) := interch_iff_supports_of_minComplete (base := base) (prem := prem)
    (Q := Q) (a := a) (b := b) (minComplete_of_finite _ (hf C hC)) (minComplete_of_finite _ (hf C hC))
    (minComplete_of_finite _ (hf C hC)) (minComplete_of_finite _ (hf C hC))
  have cut (q : M → Prop) (C S : Set P) :
      IsSupport base prem q {False} C S ↔ S ⊆ C ∧ IsSupport base prem q {False} S S :=
    ⟨fun h => ⟨h.1, subset_rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  constructor
  · intro h S hS
    have := (key S hS).1 fun T hT => h T (h𝒮 hT hS)
    exact ⟨this.1 S, this.2 S⟩
  · intro h S hS
    refine (key S hS).2 ⟨fun T => ?_, fun T => ?_⟩ S subset_rfl <;> rw [cut, cut _ S] <;>
      refine and_congr_right fun hT => ?_
    exacts [(h T (h𝒮 hT hS)).1, (h T (h𝒮 hT hS)).2]

theorem interch_iff_pointwise {ι : Type} {base : Set M} {Γ : ι → Set M} (hΓ : ∀ i, Γ i ⊆ base)
    (hs : ∀ m ∈ base, ∃ i, Γ i = {m}) (φ ψ : M → Prop) :
    (∀ i, verdict φ (Γ i) = verdict ψ (Γ i)) ↔ ∀ m ∈ base, φ m ↔ ψ m := by
  refine ⟨fun h m hm => ?_, fun h i => ?_⟩
  · obtain ⟨i, hi⟩ := hs m hm
    simpa [verdict, hi] using congrArg Prod.fst (h i)
  · have (m) (hm : m ∈ Γ i) := h m (hΓ i hm)
    simp +contextual only [verdict, this]

end Cascade.Withdrawal.FollowUps.Referent
