import CascadeMemory.Support.Grounds.Limits.Grounds

open Cascade.Withdrawal (LabelLoss.R rBase rPrem rR)
open Cascade.Withdrawal.LabelLoss (R Resp)

/-!
# Grounds after a withdrawal, and what equal labelled grounds leave open

`D` on a smaller catalogue is `D` on the larger one cut down (`truncate_D`), so whether a demand stays resolved after a
withdrawal is `Cascade.Withdrawal.resolution_survives_iff`, and its infinite counterexample
`Cascade.Withdrawal.survives_fails_infinite` applies to `D` in the model of `recovery_fails_infinite`.

Equal grounds for every response give equal warranted responses when every `Dset a` is complete, for both demands
(`up_eq_of_minDset_eq`).  Completeness for only one of them is not enough: the warranted responses can then differ
(`minDset_eq_needs_minComplete`).  And two demands with the same `D` need not be relabellings of each other: no
injective relabelling of responses carries `Rflat` into `LabelLoss.R` (`flat_not_relabelling`).
-/

namespace Cascade.Support.Grounds.Limits.Withdrawal

open _root_.Organization.Incidence Cascade.Support Inquiry.RestrictionFutures.MeetFutures Grounds Limits
open Cascade.Withdrawal (Grounds MinComplete infSets not_isGround_infSets grounds_infSets)

section Withdraw
variable {M A P' : Type} {R : M → A → Prop} {base : Set M} {prem : P' → M → Prop}

theorem truncate_D {C C' : Set P'} (hC : C' ⊆ C) (S : Set P') :
    S ∈ D R base prem C' ↔ S ⊆ C' ∧ S ∈ D R base prem C := by
  rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.trans hC, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

end Withdraw

/-! ### `up_eq_of_minDset_eq` needs both completeness hypotheses -/

/-- Situations are sets of premises; a situation satisfies the premises it contains. -/
def premN : ℕ → Set ℕ → Prop := fun p x => p ∈ x
/-- One answer, acceptable at the infinite situations. -/
def Rinf : Set ℕ → Unit → Prop := fun x _ => x.Infinite
/-- One answer, acceptable nowhere. -/
def Rnil : Set ℕ → Unit → Prop := fun _ _ => False

theorem self_mem_fam (S : Set ℕ) : S ∈ fam Set.univ premN S := ⟨trivial, fun _ hp => hp⟩

theorem up_Rinf (S : Set ℕ) : () ∈ up Rinf (fam Set.univ premN S) ↔ S.Infinite := by
  constructor
  · intro h; exact h (self_mem_fam S)
  · intro h x hx
    exact h.mono (fun p hp => hx.2 p hp)

theorem Dset_Rnil (a : Unit) : Dset Rnil Set.univ premN Set.univ a = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h⟩
  exact h (self_mem_fam S)

theorem Dset_Rinf (a : Unit) : Dset Rinf Set.univ premN Set.univ a = infSets := by
  ext S
  cases a
  exact ⟨fun h => (up_Rinf S).1 h.2, fun h => ⟨Set.subset_univ _, (up_Rinf S).2 h⟩⟩

theorem minDset_eq_needs_minComplete :
    (∀ a, Grounds (Dset Rinf Set.univ premN Set.univ a) Set.univ =
        Grounds (Dset Rnil Set.univ premN Set.univ a) Set.univ) ∧
      (∀ a, MinComplete (Dset Rnil Set.univ premN Set.univ a) Set.univ) ∧
      ¬ (∀ a, MinComplete (Dset Rinf Set.univ premN Set.univ a) Set.univ) ∧
      up Rinf (fam Set.univ premN Set.univ) ≠ up Rnil (fam Set.univ premN Set.univ) := by
  refine ⟨fun a => ?_, fun a T _ hT => ?_, fun hc => ?_, fun h => ?_⟩
  · rw [Dset_Rinf, Dset_Rnil, grounds_infSets]
    ext S; exact ⟨fun h => h.elim, fun h => h.2.1⟩
  · rw [Dset_Rnil] at hT; exact hT.elim
  · obtain ⟨N, -, hN⟩ := hc () Set.univ subset_rfl (by rw [Dset_Rinf]; exact Set.infinite_univ)
    rw [Dset_Rinf] at hN
    exact not_isGround_infSets N hN
  · have h1 : () ∈ up Rinf (fam Set.univ premN Set.univ) := (up_Rinf _).2 Set.infinite_univ
    rw [h] at h1
    exact h1 (self_mem_fam _)

/-! ### `flat_keeps_both` is not a relabelling -/

open LabelLoss in
theorem flat_not_relabelling :
    ¬ ∃ σ : Resp → Resp, Function.Injective σ ∧ ∀ m x, Rflat m x → LabelLoss.R m (σ x) := by
  rintro ⟨σ, hσ, h⟩
  have ha := h (true, false) .a rfl
  have hb := h (true, false) .b rfl
  have hne : σ .a ≠ σ .b := fun e => by cases hσ e
  generalize σ .a = x at ha hne
  generalize σ .b = y at hb hne
  cases x <;> cases y <;> simp_all [LabelLoss.R]

end Cascade.Support.Grounds.Limits.Withdrawal
