import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# Replies that are also evidence

In `Referent` the reply changes only what the follow-up asks about.  When replies are given by a known selection
rule `o`, reply `a` also restricts the family to the situations where `o m = a`.  Interchangeability is again
agreement of Yes and No ground families, each now taken over the reply's own base.  The restriction keeps every Yes
and every No, since it only removes situations, and it gains a Yes exactly when some situation is against it and all
of those give another reply.  Under a legal rule (`o m` is acceptable at `m`) the reply stays warranted on its
own cell whatever is withdrawn (`Cascade.Histories.Edits.Examples.MissingA4.selected_sub_compatible`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

variable {M A P : Type}

/-- Interchangeability when reply `a` comes with its own evidence `base a`: the same follow-up verdict on every
`S ⊆ C`.  A constant `base` gives `Interch`; a selection rule `o` gives `base a = {m ∈ base₀ | o m = a}`. -/
def EvidenceInterch (base : A → Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop) (a b : A) : Prop :=
  ∀ S ⊆ C, verdict (Q a) (fam (base a) prem S) = verdict (Q b) (fam (base b) prem S)

theorem evidenceInterch_iff_grounds (base : A → Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)
    (a b : A) :
    EvidenceInterch base prem C Q a b ↔
      YesG (base a) prem C Q a = YesG (base b) prem C Q b ∧
        NoG (base a) prem C Q a = NoG (base b) prem C Q b := by
  simp only [EvidenceInterch, Prod.ext_iff, eq_iff_iff, verdict_fst_iff, verdict_snd_iff, forall_and, YesG, NoG,
    Support.Grounds.Dset, Set.ext_iff, Set.mem_ofPred_eq, and_congr_right_iff]

/-- For the No, take `¬ φ` for `φ`. -/
theorem yes_gained_by_selection_iff (base : Set M) (prem : P → M → Prop) (S : Set P) (φ : M → Prop)
    (o : M → A) (a : A) :
    (verdict φ (fam {m ∈ base | o m = a} prem S)).1 ∧ ¬ (verdict φ (fam base prem S)).1 ↔
      (∃ m ∈ fam base prem S, ¬ φ m) ∧ ∀ m ∈ fam base prem S, ¬ φ m → o m ≠ a := by
  simp only [verdict, fam, Set.mem_ofPred_eq]
  grind

end Cascade.Withdrawal.FollowUps.Referent
