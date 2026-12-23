import CascadeMemory.Support.Grounds.Grounds

/-!
# Follow-ups whose meaning is fixed by the reply

A follow-up is `Q : A → M → Prop`: `Q a` is the yes/no question asked after reply `a`.  Its verdict on a family `Γ` is
the pair `verdict (Q a) Γ = (∀ m ∈ Γ, Q a m, ∀ m ∈ Γ, ¬ Q a m)`; both components hold exactly on the empty family.
`Γ_S` is `Cascade.Support.fam base prem S`.  The sets of premises that give Yes and No after reply `a` are the ground
families `Support.Grounds.Dset` of the relations `flip Q` and `Qneg Q`.

* **Withdrawal.**  A Yes is an exclusion of `False`, a No an exclusion of `False` for the negated question
  (`yes_iff_excludes`, `no_iff_excludes`), so on complete catalogues their survival is read from supports
  (`yes_iff_support_iff_minComplete` in `SupportForms`).  Only the supports of `Q a` matter, whatever makes the reply
  acceptable (`yes_survival_of_same_supports`): the reply's own grounds do not fix the follow-up
  (`Examples.Valve.reply_grounds_do_not_fix_followup`).
* **Interchangeable replies.**  `Interch` says that two replies give the same verdict on every part of the catalogue.
  It is an equivalence (`interch_equivalence`), agreement of the Yes and No ground families (`interch_iff_grounds`),
  and on complete catalogues agreement of their supports (`interch_iff_supports_of_minComplete` in
  `CompleteCatalogues`).  Agreement on the whole catalogue is not enough (`Examples.Valve.interch_at_C_not_interch`).
  It is the case of one base of `EvidenceInterch`, where each reply restricts the family by its own evidence and the
  ground families are taken over the reply's own base (`evidenceInterch_iff_grounds`).
* **Referent maps.**  When the follow-up after `a` asks about the referent `f a` of the same relation `R`, the ground
  families are those of `f a` (`interch_referent_iff`).
* **Two valves.**  Each reply says that one valve works, and the follow-up asks about the other.  Withdrawing a premise
  can lose a reply and keep its follow-up, or the reverse (`Examples.Valve.valve_separation`).  So the verdict after the
  withdrawal is not a function of the families and the warranted sets
  (`Examples.Valve.followup_not_function_of_warrant`), and `Interch` is not fixed by `R` and the premises
  (`Examples.Valve.interch_not_function_of_R`).
* **Edits.**  A use is unchanged by every edit of a set iff it is constant along the edits
  (`Examples.Factor.invariant_iff_const_on_reach`).
-/

namespace Cascade.Withdrawal.FollowUps.Referent

open _root_.Organization.Incidence Cascade.Support Inquiry.RestrictionFutures.MeetFutures Support.Grounds

/-- The verdict of a yes/no question `φ` on a family `Γ`: (yes warranted, no warranted).
Both hold exactly when `Γ` is empty. -/
def verdict {M : Type} (φ : M → Prop) (Γ : Set M) : Prop × Prop :=
  (∀ m ∈ Γ, φ m, ∀ m ∈ Γ, ¬ φ m)

section General
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- The follow-up read as a response relation is `flip Q`: reply `a` is "accepted" at `m` iff
`Q a m`.  This is its negation as a response relation. -/
def Qneg : M → A → Prop := fun m a => ¬ Q a m

/-- Per-answer ground family of the follow-up's Yes after reply `a`. -/
def YesG (a : A) : Set (Set P) := Dset (flip Q) base prem C a
/-- Per-answer ground family of the follow-up's No after reply `a`. -/
def NoG (a : A) : Set (Set P) := Dset (Qneg Q) base prem C a

theorem verdict_fst_iff (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).1 ↔ a ∈ up (flip Q) (fam base prem S) := Iff.rfl
theorem verdict_snd_iff (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).2 ↔ a ∈ up (Qneg Q) (fam base prem S) := Iff.rfl

/-! ## Where the withdrawal reaches the follow-up -/

theorem yes_after_withdraw_iff (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (C \ Y))).1 ↔ C \ Y ∈ YesG base prem C Q a :=
  ⟨fun h => ⟨Set.sdiff_subset, h⟩, fun h => h.2⟩

theorem no_after_withdraw_iff (a : A) (Y : Set P) :
    (verdict (Q a) (fam base prem (C \ Y))).2 ↔ C \ Y ∈ NoG base prem C Q a :=
  ⟨fun h => ⟨Set.sdiff_subset, h⟩, fun h => h.2⟩

theorem yes_iff_excludes (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).1 ↔ Excludes base prem (Q a) {False} S :=
  mem_up_fam_iff_excludes (flip Q) base prem S a

theorem no_iff_excludes (a : A) (S : Set P) :
    (verdict (Q a) (fam base prem S)).2 ↔ Excludes base prem (fun m => ¬ Q a m) {False} S :=
  mem_up_fam_iff_excludes (Qneg Q) base prem S a

end General

theorem yes_survival_of_same_supports {M P : Type} [DecidableEq P] {base : Set M}
    {prem : P → M → Prop} (C : Finset P) {φ ψ : M → Prop}
    (h : ∀ S, IsSupport base prem φ {False} ↑C S ↔ IsSupport base prem ψ {False} ↑C S)
    (Y : Set P) :
    (verdict φ (fam base prem (↑C \ Y))).1 ↔ (verdict ψ (fam base prem (↑C \ Y))).1 := by
  rw [yes_iff_excludes base prem (fun (_ : Unit) => φ) (), yes_iff_excludes base prem (fun (_ : Unit) => ψ) (),
    exclusion_survives_iff_finite C.finite_toSet, exclusion_survives_iff_finite C.finite_toSet]
  exact exists_congr fun S => and_congr_left fun _ => h S

/-! ## Interchangeability -/

section Interch
variable {M A P : Type}

/-- Interchangeability when reply `a` comes with its own evidence `base a`: the same follow-up verdict on every
`S ⊆ C`.  A selection rule `o` gives `base a = {m ∈ base₀ | o m = a}`. -/
def EvidenceInterch (base : A → Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop) (a b : A) : Prop :=
  ∀ S ⊆ C, verdict (Q a) (fam (base a) prem S) = verdict (Q b) (fam (base b) prem S)

theorem evidenceInterch_iff_grounds (base : A → Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)
    (a b : A) :
    EvidenceInterch base prem C Q a b ↔
      YesG (base a) prem C Q a = YesG (base b) prem C Q b ∧
        NoG (base a) prem C Q a = NoG (base b) prem C Q b := by
  simp only [EvidenceInterch, Prod.ext_iff, eq_iff_iff, verdict_fst_iff, verdict_snd_iff, forall_and, YesG, NoG,
    Dset, Set.ext_iff, Set.mem_ofPred_eq, and_congr_right_iff]

variable (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- `a ≈_C b`: replies `a` and `b` give the same follow-up verdict on every `Γ_S`, `S ⊆ C`.
The family is the same for both replies, so a reply is treated as saying nothing about the situation. -/
def Interch (a b : A) : Prop := EvidenceInterch (fun _ => base) prem C Q a b

theorem interch_iff_grounds (a b : A) :
    Interch base prem C Q a b ↔
      YesG base prem C Q a = YesG base prem C Q b ∧ NoG base prem C Q a = NoG base prem C Q b :=
  evidenceInterch_iff_grounds (fun _ => base) prem C Q a b

end Interch

section Supports
variable {M A P : Type} {base : Set M} {prem : P → M → Prop}

theorem isSupport_congr {B : Type} {q₁ q₂ : M → B} {X : Set B} {C : Set P}
    (h : ∀ S ⊆ C, Excludes base prem q₁ X S ↔ Excludes base prem q₂ X S) (S : Set P) :
    IsSupport base prem q₁ X C S ↔ IsSupport base prem q₂ X C S := by
  constructor
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (h S hSC).1 hx, fun T hT hTx => hmin T hT ((h T (hT.subset.trans hSC)).2 hTx)⟩
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, (h S hSC).2 hx, fun T hT hTx => hmin T hT ((h T (hT.subset.trans hSC)).1 hTx)⟩

theorem Dset_eq_iff_excludes (R : M → A → Prop) (C : Set P) (a b : A) :
    Dset R base prem C a = Dset R base prem C b ↔
      ∀ S ⊆ C, Excludes base prem (fun m => R m a) {False} S ↔
        Excludes base prem (fun m => R m b) {False} S := by
  rw [Dset_eq_excludes, Dset_eq_excludes, Set.ext_iff]
  exact ⟨fun h S hS => (and_iff_right hS).symm.trans ((h S).trans (and_iff_right hS)),
    fun h S => ⟨fun ⟨hS, hx⟩ => ⟨hS, (h S hS).1 hx⟩, fun ⟨hS, hx⟩ => ⟨hS, (h S hS).2 hx⟩⟩⟩

end Supports

section Kernel
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P) (Q : A → M → Prop)

/-- The future of reply `a`: the follow-up verdict at each subcatalogue of `C`. -/
def future (a : A) : {S : Set P // S ⊆ C} → Prop × Prop :=
  fun S => verdict (Q a) (fam base prem S.1)

theorem interch_iff_future_eq (a b : A) :
    Interch base prem C Q a b ↔ future base prem C Q a = future base prem C Q b :=
  ⟨fun h => funext fun S => h S.1 S.2, fun h S hS => congrFun h ⟨S, hS⟩⟩

theorem interch_equivalence : Equivalence (Interch base prem C Q) :=
  ⟨fun _ _ _ => rfl, fun h S hS => (h S hS).symm, fun h h' S hS => (h S hS).trans (h' S hS)⟩

end Kernel

/-! ## Referent maps -/

section Referent
variable {M A B P : Type} (base : Set M) (prem : P → M → Prop) (C : Set P)
  (R : M → B → Prop) (f : A → B)

theorem yesG_referent (a : A) :
    YesG base prem C (fun a m => R m (f a)) a = Dset R base prem C (f a) := rfl

theorem noG_referent (a : A) :
    NoG base prem C (fun a m => R m (f a)) a = Dset (fun m c => ¬ R m c) base prem C (f a) := rfl

theorem interch_referent_iff (a b : A) :
    Interch base prem C (fun a m => R m (f a)) a b ↔
      Dset R base prem C (f a) = Dset R base prem C (f b) ∧
      Dset (fun m c => ¬ R m c) base prem C (f a) =
        Dset (fun m c => ¬ R m c) base prem C (f b) :=
  interch_iff_grounds base prem C _ a b

end Referent

/-! ## Two valves -/

end Cascade.Withdrawal.FollowUps.Referent
namespace Cascade.Withdrawal.FollowUps.Examples.Valve
open _root_.Organization.Incidence Cascade.Support Cascade.Inquiry.RestrictionFutures.MeetFutures
  Cascade.Support.Grounds

inductive St | leftOnly | rightOnly | both
  deriving DecidableEq

inductive Side | left | right
  deriving DecidableEq

inductive Prem | tL | tR
  deriving DecidableEq

/-- The response relation: reply `a` ("valve `a` works") is acceptable at `m`, that is, valve `a`
works in situation `m`. -/
def R : St → Side → Prop
  | m, .left => m = .leftOnly ∨ m = .both
  | m, .right => m = .rightOnly ∨ m = .both

/-- The premise stating that valve `a` works. -/
def tOf : Side → Prem
  | .left => .tL
  | .right => .tR

/-- `tL`: "Left works"; `tR`: "Right works". -/
def prem : Prem → St → Prop
  | .tL => fun m => R m .left
  | .tR => fun m => R m .right

def other : Side → Side
  | .left => .right
  | .right => .left

/-- The follow-up after reply `a`: "does the other one work?" -/
def Q : Side → St → Prop := fun a m => R m (other a)

/-- `Γ_S`. -/
abbrev Γ (S : Set Prem) : Set St := fam Set.univ prem S

/-- The catalogue after withdrawing `tL`. -/
abbrev W : Set Prem := Set.univ \ {Prem.tL}

theorem prem_tOf (a : Side) : prem (tOf a) = fun m => R m a := by cases a <;> rfl

theorem works_all_iff (a : Side) (S : Set Prem) : (∀ m ∈ Γ S, R m a) ↔ tOf a ∈ S := by
  constructor
  · intro h
    by_contra hn
    cases a with
    | left =>
      have hm : St.rightOnly ∈ Γ S := ⟨trivial, fun p hp => by
        cases p with
        | tL => exact absurd hp hn
        | tR => exact Or.inl rfl⟩
      rcases h _ hm with h | h <;> cases h
    | right =>
      have hm : St.leftOnly ∈ Γ S := ⟨trivial, fun p hp => by
        cases p with
        | tL => exact Or.inl rfl
        | tR => exact absurd hp hn⟩
      rcases h _ hm with h | h <;> cases h
  · intro h m hm
    have := hm.2 (tOf a) h
    rwa [prem_tOf] at this

theorem both_mem (S : Set Prem) : St.both ∈ Γ S :=
  ⟨trivial, fun p _ => by cases p <;> exact Or.inr rfl⟩

theorem not_fails_all (a : Side) (S : Set Prem) : ¬ ∀ m ∈ Γ S, ¬ R m a :=
  fun h => h _ (both_mem S) (by cases a <;> exact Or.inr rfl)

theorem tL_mem_univ : Prem.tL ∈ (Set.univ : Set Prem) := trivial
theorem tR_mem_univ : Prem.tR ∈ (Set.univ : Set Prem) := trivial
theorem tR_mem_W : Prem.tR ∈ W := ⟨trivial, by simp⟩
theorem tL_not_mem_W : Prem.tL ∉ W := fun h => h.2 rfl

theorem valve_separation :
    (Side.left ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ Set.univ) ∧
      (Referent.verdict (Q .left) (Γ Set.univ)).1 ∧ ¬ (Referent.verdict (Q .left) (Γ Set.univ)).2 ∧
      (Referent.verdict (Q .right) (Γ Set.univ)).1 ∧ ¬ (Referent.verdict (Q .right) (Γ Set.univ)).2) ∧
    (Side.left ∉ up R (Γ W) ∧ (Referent.verdict (Q .left) (Γ W)).1) ∧
    (Side.right ∈ up R (Γ W) ∧ ¬ (Referent.verdict (Q .right) (Γ W)).1 ∧
      ¬ (Referent.verdict (Q .right) (Γ W)).2) := by
  refine ⟨⟨(works_all_iff .left _).2 trivial, (works_all_iff .right _).2 trivial,
    (works_all_iff .right _).2 trivial, not_fails_all .right _,
    (works_all_iff .left _).2 trivial, not_fails_all .left _⟩,
    ⟨fun h => tL_not_mem_W ((works_all_iff .left _).1 h), (works_all_iff .right _).2 tR_mem_W⟩,
    ⟨(works_all_iff .right _).2 tR_mem_W, fun h => tL_not_mem_W ((works_all_iff .left _).1 h),
      not_fails_all .left _⟩⟩

theorem followup_not_function_of_warrant :
    ¬ ∃ F : Set St → Set St → Set Side → Set Side → Prop × Prop,
      ∀ a ∈ up R (Γ Set.univ),
        Referent.verdict (Q a) (Γ W) = F (Γ Set.univ) (Γ W) (up R (Γ Set.univ)) (up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨hl, hr, -⟩, ⟨-, hyes⟩, ⟨-, hno, -⟩⟩ := valve_separation
  have h := (hF _ hl).trans (hF _ hr).symm
  exact hno (cast (congrArg Prod.fst h) hyes)

theorem reply_survival_indep_followup :
    (Side.right ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ W) ∧
      (Referent.verdict (Q .right) (Γ Set.univ)).1 ∧ ¬ (Referent.verdict (Q .right) (Γ W)).1) ∧
    (Side.left ∈ up R (Γ Set.univ) ∧ Side.left ∉ up R (Γ W) ∧
      (Referent.verdict (Q .left) (Γ Set.univ)).1 ∧ (Referent.verdict (Q .left) (Γ W)).1) := by
  obtain ⟨⟨hl, hr, hyl, -, hyr, -⟩, ⟨hl', hyl'⟩, ⟨hr', hyr', -⟩⟩ := valve_separation
  exact ⟨⟨hr, hr', hyr, hyr'⟩, ⟨hl, hl', hyl, hyl'⟩⟩

theorem survival_not_implies :
    (¬ ∀ a, (a ∈ up R (Γ Set.univ) ∧ a ∈ up R (Γ W)) →
        ((Referent.verdict (Q a) (Γ Set.univ)).1 → (Referent.verdict (Q a) (Γ W)).1)) ∧
    (¬ ∀ a, ((Referent.verdict (Q a) (Γ Set.univ)).1 ∧ (Referent.verdict (Q a) (Γ W)).1) →
        (a ∈ up R (Γ Set.univ) → a ∈ up R (Γ W))) := by
  obtain ⟨⟨hr, hr', hyr, hyr'⟩, ⟨hl, hl', hyl, hyl'⟩⟩ := reply_survival_indep_followup
  exact ⟨fun h => hyr' (h .right ⟨hr, hr'⟩ hyr), fun h => hl' (h .left ⟨hyl, hyl'⟩ hl)⟩

/-! ### Supports of the reply and of the follow-up -/

theorem Dset_works (C : Set Prem) (a : Side) :
    Dset R Set.univ prem C a = {S | S ⊆ C ∧ {tOf a} ⊆ S} := by
  ext S
  exact and_congr_right fun _ => (works_all_iff a S).trans Set.singleton_subset_iff.symm

theorem supports_R (a : Side) (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m a) {False} Set.univ S ↔ S = {tOf a} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_works,
    LabelLoss.min_principal (Set.subset_univ _)]
  rfl

theorem supports_Q (a : Side) (S : Set Prem) :
    IsSupport Set.univ prem (Q a) {False} Set.univ S ↔ S = {tOf (other a)} :=
  supports_R (other a) S

theorem Q_is_referent : Q = fun a m => R m (other a) := rfl

theorem reply_grounds_do_not_fix_followup :
    (∀ S, IsSupport Set.univ prem (fun m => R m .left) {False} Set.univ S ↔ S = {Prem.tL}) ∧
    (Referent.verdict (fun m => R m .left) (Γ (Set.univ \ {Prem.tR}))).1 ∧
    ¬ (Referent.verdict (Q .left) (Γ (Set.univ \ {Prem.tR}))).1 := by
  refine ⟨supports_R .left, (works_all_iff .left _).2 ⟨trivial, by simp [tOf]⟩,
    fun h => ((works_all_iff .right _).1 h).2 rfl⟩

/-! ### Interchangeability in the valve -/

theorem NoG_empty (a : Side) (C : Set Prem) : Referent.NoG Set.univ prem C Q a = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h => not_fails_all (other a) _ h.2

theorem YesG_eq (a : Side) (C : Set Prem) :
    Referent.YesG Set.univ prem C Q a = {S | S ⊆ C ∧ {tOf (other a)} ⊆ S} :=
  Dset_works C (other a)

theorem interch_at_C :
    Referent.verdict (Q .left) (Γ Set.univ) = Referent.verdict (Q .right) (Γ Set.univ) := by
  obtain ⟨⟨-, -, hyl, hnl, hyr, hnr⟩, -⟩ := valve_separation
  exact Prod.ext (propext (iff_of_true hyl hyr)) (propext (iff_of_false hnl hnr))

theorem interch_at_C_not_interch :
    Referent.verdict (Q .left) (Γ Set.univ) = Referent.verdict (Q .right) (Γ Set.univ) ∧
      ¬ Referent.Interch Set.univ prem Set.univ Q .left .right := by
  refine ⟨interch_at_C, fun h => ?_⟩
  obtain ⟨-, ⟨-, hyl⟩, ⟨-, hyr, -⟩⟩ := valve_separation
  exact hyr (cast (congrArg Prod.fst (h W Set.sdiff_subset)) hyl)

theorem tOf_other_inj {a b : Side} (h : tOf (other a) = tOf (other b)) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem interch_iff_eq (a b : Side) : Referent.Interch Set.univ prem Set.univ Q a b ↔ a = b := by
  rw [Referent.interch_iff_grounds, NoG_empty, NoG_empty, YesG_eq, YesG_eq]
  refine ⟨fun hh => tOf_other_inj ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
  have h := hh.1
  have hm : ({tOf (other a)} : Set Prem) ∈ {S : Set Prem | S ⊆ Set.univ ∧ {tOf (other b)} ⊆ S} := by
    rw [← h]; exact ⟨Set.subset_univ _, subset_rfl⟩
  exact (Set.singleton_subset_iff.1 hm.2).symm

theorem interch_strictly_finer_than_warranted :
    (∀ a b, a ∈ up R (Γ Set.univ) → b ∈ up R (Γ Set.univ) →
        Referent.Interch Set.univ prem Set.univ Q a b →
          (a ∈ up R (Γ Set.univ) ∧ b ∈ up R (Γ Set.univ))) ∧
      Side.left ∈ up R (Γ Set.univ) ∧ Side.right ∈ up R (Γ Set.univ) ∧
      ¬ Referent.Interch Set.univ prem Set.univ Q .left .right :=
  ⟨fun _ _ ha hb _ => ⟨ha, hb⟩, valve_separation.1.1, valve_separation.1.2.1,
    interch_at_C_not_interch.2⟩

/-- A follow-up that ignores the reply: "does some valve work?" -/
def Qsome : Side → St → Prop := fun _ m => R m .left ∨ R m .right

theorem interch_Qsome (a b : Side) : Referent.Interch Set.univ prem Set.univ Qsome a b :=
  fun _ _ => rfl

theorem interch_not_function_of_R :
    ¬ ∃ Φ : Side → Side → Prop,
      (∀ a b, Φ a b ↔ Referent.Interch Set.univ prem Set.univ Qsome a b) ∧
      (∀ a b, Φ a b ↔ Referent.Interch Set.univ prem Set.univ Q a b) := by
  rintro ⟨Φ, h1, h2⟩
  exact interch_at_C_not_interch.2 ((h2 _ _).1 ((h1 _ _).2 (interch_Qsome _ _)))

end Cascade.Withdrawal.FollowUps.Examples.Valve

/-! ## Edits that leave a use unchanged -/

namespace Cascade.Withdrawal.FollowUps.Examples.Factor
open _root_.Organization.Incidence Cascade.Support Cascade.Inquiry.RestrictionFutures.MeetFutures
  Cascade.Support.Grounds

theorem comp_edit_eq {S Asp V : Type} (π : S → Asp) (g : Asp → V) (ε : S → S) (h : π ∘ ε = π) :
    (g ∘ π) ∘ ε = g ∘ π := by
  rw [Function.comp_assoc, h]

/-- One edit step from `s` to `t`. -/
def Step {S : Type} (E : Set (S → S)) (s t : S) : Prop := ∃ ε ∈ E, t = ε s

theorem invariant_iff_const_on_reach {S V : Type} (u : S → V) (E : Set (S → S)) :
    (∀ ε ∈ E, u ∘ ε = u) ↔ ∀ s t, Relation.ReflTransGen (Step E) s t → u s = u t := by
  constructor
  · intro H s t hst
    induction hst with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨ε, hε, rfl⟩ := hbc
      exact ih.trans (congrFun (H ε hε) _).symm
  · intro H ε hε
    funext s
    exact (H s (ε s) (Relation.ReflTransGen.single ⟨ε, hε, rfl⟩)).symm

end Cascade.Withdrawal.FollowUps.Examples.Factor
