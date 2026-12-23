import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures
import Cascade.Support
import Organization.Incidence
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Withdrawal.Resolution

open Cascade.Withdrawal (LabelLoss.R rBase rPrem rR)
open Cascade.Withdrawal.LabelLoss (Prem Prem.p Prem.q R R' Resp Resp.a Resp.b prem)

open Cascade.Inquiry.Issues.MentionSome (up_subset_exImg up_antitone exImg_mono)

/-!
# Grounds of a demand, and what a shrinking family settles

A demand is a relation `R m a`: in situation `m` the response `a` is acceptable.  For a family `Γ` of situations,
`up R Γ` are the responses acceptable throughout it and `exImg R Γ` those acceptable somewhere in it; `T R Γ` are the
undecided ones.  `Γ_S = Cascade.Support.fam base prem S` is the family that the premise set `S` admits.

* **What shrinking settles.**  When `Γ` shrinks to a nonempty `Γ'`, the newly settled responses are the disjoint union
  of those that become uniformly acceptable and those that become acceptable nowhere (`T_sdiff`, `T_pieces_disjoint`,
  `T_pieces_subset`), and `T` shrinks properly exactly when one of the two parts changes (`T_ssubset_iff`).  An empty
  `Γ'` breaks the law, the first inclusion and the corollary (`T_sdiff_needs_nonempty`).  Being acceptable nowhere is
  being uniformly unacceptable (`compl_exImg`), so where nothing is uniformly acceptable on `Γ'` all that is newly
  settled is settled negatively, also for empty `Γ'` (`T_sdiff_of_up_empty`, `newly_settled_negative`).
* **Families of premise sets.**  `Dset R base prem C a` are the subsets of the catalogue `C` that warrant `a`, and
  `D R base prem C` those that warrant some response: the families `Cascade.Withdrawal.Warranting` and `Resolving` cut
  down to `C` (`Dset_eq_cut_warranting`, `D_eq_cut_resolving`), which changes neither their grounds in `C` nor
  completeness there (`grounds_cut`, `minComplete_cut`).  So the criteria for surviving a withdrawal
  (`Cascade.Withdrawal.response_survives_iff`, `resolution_survives_iff`) are statements about them.  The grounds of
  `Dset a` are the supports for excluding `False` from the question `m ↦ R m a` (`mem_min_Dset_iff_isSupport`).
* **Minimal members.**  A ground of `D` is a ground of some `Dset a` (`Min_D_subset`), and even a minimal one among all
  of these (`Min_D_subset_Min_union`).  The converse of the latter needs a hypothesis (`Min_D_eq_needs_hyp`);
  `Limits.Min_D_eq_of_Hstar` has one that follows from completeness of `D`, and from completeness of every `Dset a`.
  These two are independent (`Cascade.Withdrawal.responses_complete_resolution_not`,
  `resolution_complete_response_not`).
* **Recovery.**  A complete `D` is recovered from its grounds (`recovers_of_minComplete`), in particular over a finite
  catalogue.  Over an infinite one it need not be, even where the two families of minimal members agree
  (`recovery_fails_infinite`).
* **Labels.**  The grounds of `D` do not say which responses are warranted: a withdrawal can keep them all and lose a
  response (`LabelLoss.label_loss`).  Two demands that are resolved by the same subfamilies of `base` have the same `D`
  on every catalogue (`D_eq_of_sameIssue`), and can keep different responses (`SameIssue.different_answers`).  The
  labelled family `a ↦ Dset a` does determine the warranted responses (`up_eq_of_Dset_eq`), and so do its grounds when
  every `Dset a` is complete (`up_eq_of_minDset`, `up_eq_of_minDset_eq`).
* **Realization.**  Every family of upward-closed families of premise sets is `a ↦ Dset a` for some demand
  (`realize_Dset`).
-/

namespace Cascade.Support.Grounds

open _root_.Organization.Incidence Cascade.Support Inquiry.RestrictionFutures.MeetFutures
open Cascade.Withdrawal (IsGround Grounds MinComplete minComplete_of_finite infSets isUpperSet_infSets grounds_infSets)

/-! ## What a shrinking family settles -/

section Transition
variable {M A : Type} (R : M → A → Prop)

theorem mem_up (Γ : Set M) (a : A) : a ∈ up R Γ ↔ ∀ m ∈ Γ, R m a := Iff.rfl
theorem mem_exImg (Γ : Set M) (a : A) :
    a ∈ exImg R Γ ↔ ∃ m ∈ Γ, R m a := Iff.rfl

/-- The undecided responses: acceptable somewhere in `Γ`, but not throughout. -/
def T (Γ : Set M) : Set A := exImg R Γ \ up R Γ

theorem T_sdiff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ \ T R Γ' = (up R Γ' \ up R Γ) ∪ (exImg R Γ \ exImg R Γ') := by
  have h1 := up_antitone R hsub
  have h2 := exImg_mono R hsub
  have h3 := up_subset_exImg R hne
  ext a
  simp only [T, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hP, hW⟩, hn⟩
    by_cases hP' : a ∈ exImg R Γ'
    · exact Or.inl ⟨by by_contra hW'; exact hn ⟨hP', hW'⟩, hW⟩
    · exact Or.inr ⟨hP, hP'⟩
  · rintro (⟨hW', hW⟩ | ⟨hP, hP'⟩)
    · exact ⟨⟨h2 (h3 hW'), hW⟩, fun h => h.2 hW'⟩
    · exact ⟨⟨hP, fun hW => hP' (h3 (h1 hW))⟩, fun h => hP' h.1⟩

theorem T_pieces_disjoint {Γ' : Set M} (Γ : Set M) (hne : Γ'.Nonempty) :
    Disjoint (up R Γ' \ up R Γ) (exImg R Γ \ exImg R Γ') :=
  Set.disjoint_left.2 fun _ h h' => h'.2 (up_subset_exImg R hne h.1)

theorem T_pieces_subset {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    up R Γ' \ up R Γ ⊆ T R Γ ∧ exImg R Γ \ exImg R Γ' ⊆ T R Γ := by
  have := T_sdiff R hsub hne
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inl ha
    exact h.1
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inr ha
    exact h.1

theorem T_mono {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) : T R Γ' ⊆ T R Γ :=
  fun _ ⟨hP, hW⟩ => ⟨exImg_mono R hsub hP, fun h => hW (up_antitone R hsub h)⟩

theorem ssub_iff {α : Type} {X Y : Set α} (h : X ⊆ Y) : X ⊂ Y ↔ (Y \ X).Nonempty := by
  rw [Set.ssubset_iff_of_subset h]
  exact ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩, fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩⟩

theorem T_ssubset_iff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ' ⊂ T R Γ ↔ up R Γ ⊂ up R Γ' ∨ exImg R Γ' ⊂ exImg R Γ := by
  rw [ssub_iff (T_mono R hsub), ssub_iff (up_antitone R hsub), ssub_iff (exImg_mono R hsub),
    T_sdiff R hsub hne, Set.union_nonempty]

theorem compl_exImg (Γ : Set M) : (exImg R Γ)ᶜ = up (fun m a => ¬ R m a) Γ := by
  ext a
  simp only [Set.mem_compl_iff, mem_exImg, mem_up, not_exists, not_and]

theorem T_sdiff_of_up_empty {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hW' : up R Γ' = ∅) :
    up R Γ = ∅ ∧
      T R Γ \ T R Γ' = up (fun m a => ¬ R m a) Γ' \ up (fun m a => ¬ R m a) Γ := by
  have hW : up R Γ = ∅ := Set.eq_empty_of_subset_empty (hW' ▸ up_antitone R hsub)
  refine ⟨hW, ?_⟩
  rw [← compl_exImg, ← compl_exImg]
  ext a
  simp only [T, hW, hW', Set.sdiff_empty, Set.mem_sdiff, Set.mem_compl_iff, not_not]
  tauto

theorem newly_settled_negative {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (_hW : up R Γ = ∅)
    (hW' : up R Γ' = ∅) :
    T R Γ \ T R Γ' ⊆ up (fun m a => ¬ R m a) Γ' := by
  intro a ha
  rw [(T_sdiff_of_up_empty R hsub hW').2] at ha
  exact ha.1

end Transition

/-- One situation, one response, never acceptable. -/
def Rnone : Unit → Unit → Prop := fun _ _ => False

theorem T_sdiff_needs_nonempty :
    T Rnone Set.univ \ T Rnone ∅ ≠
        (up Rnone ∅ \ up Rnone Set.univ) ∪ (exImg Rnone Set.univ \ exImg Rnone ∅) ∧
      ¬ (up Rnone ∅ \ up Rnone Set.univ ⊆ T Rnone Set.univ) ∧
      ¬ (T Rnone ∅ ⊂ T Rnone Set.univ ↔
          up Rnone Set.univ ⊂ up Rnone ∅ ∨ exImg Rnone ∅ ⊂ exImg Rnone Set.univ) := by
  have hT : T Rnone Set.univ = ∅ := by
    ext a; simp [T, Rnone, mem_exImg]
  have hW : up Rnone Set.univ = ∅ := by
    ext a; simp [Rnone, mem_up]
  have hW0 : up Rnone ∅ = Set.univ := by
    ext a; simp [mem_up]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : () ∈ (up Rnone ∅ \ up Rnone Set.univ) ∪ (exImg Rnone Set.univ \ exImg Rnone ∅) := by
      rw [hW, hW0]; exact Or.inl ⟨trivial, id⟩
    rw [← h, hT] at this
    exact this.1
  · intro h
    have := h (show () ∈ up Rnone ∅ \ up Rnone Set.univ by rw [hW, hW0]; exact ⟨trivial, id⟩)
    rw [hT] at this; exact this
  · intro h
    have := h.2 (Or.inl (by rw [hW, hW0]; exact Set.empty_ssubset.2 ⟨(), trivial⟩))
    rw [hT] at this
    exact (Set.ssubset_iff_subset_ne.1 this).2 (Set.subset_empty_iff.1 this.1)

/-! ## Families of warranting premise sets -/

section Grounds
variable {M A P' : Type} (R : M → A → Prop) (base : Set M) (prem : P' → M → Prop) (C : Set P')

/-- Premise sets within `C` that warrant `a`: `a ∈ up R Γ_S`, `Γ_S = fam base prem S`. -/
def Dset (a : A) : Set (Set P') := {S | S ⊆ C ∧ a ∈ up R (fam base prem S)}

/-- Premise sets within `C` that warrant some response. -/
def D : Set (Set P') := ⋃ a, Dset R base prem C a

variable {R base prem C}

theorem mem_Dset {a : A} {S : Set P'} :
    S ∈ Dset R base prem C a ↔ S ⊆ C ∧ a ∈ up R (fam base prem S) := Iff.rfl

theorem mem_D {S : Set P'} : S ∈ D R base prem C ↔ ∃ a, S ∈ Dset R base prem C a :=
  Set.mem_iUnion

theorem mem_D_iff_nonempty {S : Set P'} :
    S ∈ D R base prem C ↔ S ⊆ C ∧ (up R (fam base prem S)).Nonempty :=
  ⟨fun h => let ⟨a, hS, ha⟩ := mem_D.1 h; ⟨hS, a, ha⟩,
   fun ⟨hS, a, ha⟩ => mem_D.2 ⟨a, hS, ha⟩⟩

theorem Dset_eq_cut_warranting (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ S ∈ Cascade.Withdrawal.Warranting R base prem a} := rfl

theorem D_eq_cut_resolving :
    D R base prem C = {S | S ⊆ C ∧ S ∈ Cascade.Withdrawal.Resolving R base prem} := by
  ext S
  rw [mem_D_iff_nonempty]
  exact Iff.rfl

theorem grounds_cut (U : Set (Set P')) (C : Set P') :
    Grounds {S | S ⊆ C ∧ S ∈ U} C = Grounds U C := by
  ext S
  constructor
  · rintro ⟨hSC, ⟨-, hS⟩, hmin⟩
    exact ⟨hSC, hS, fun T hT hTU => hmin T hT ⟨hT.subset.trans hSC, hTU⟩⟩
  · rintro ⟨hSC, hS, hmin⟩
    exact ⟨hSC, ⟨hSC, hS⟩, fun T hT hTU => hmin T hT hTU.2⟩

theorem minComplete_cut (U : Set (Set P')) (C : Set P') :
    MinComplete {S | S ⊆ C ∧ S ∈ U} C ↔ MinComplete U C := by
  constructor
  · intro h T hT hTU
    obtain ⟨S, hST, ⟨-, hS⟩, hmin⟩ := h T hT ⟨hT, hTU⟩
    exact ⟨S, hST, hS, fun V hV hVU => hmin V hV ⟨(hV.subset.trans hST).trans hT, hVU⟩⟩
  · intro h T hT hTU
    obtain ⟨S, hST, hS, hmin⟩ := h T hT hTU.2
    exact ⟨S, hST, ⟨hST.trans hT, hS⟩, fun V hV hVU => hmin V hV hVU.2⟩

variable (R base prem) in
theorem mem_up_fam_iff (S : Set P') (a : A) :
    a ∈ up R (fam base prem S) ↔ ¬ ∃ m ∈ base, ¬ R m a ∧ ∀ p ∈ S, prem p m := by
  constructor
  · rintro h ⟨m, hm, hn, hS⟩
    exact hn (h (show m ∈ fam base prem S from ⟨hm, hS⟩))
  · intro h m hm
    by_contra hn
    exact h ⟨m, hm.1, hn, hm.2⟩

variable (R base prem) in
theorem mem_up_fam_iff_excludes (S : Set P') (a : A) :
    a ∈ up R (fam base prem S) ↔ Excludes base prem (fun m => R m a) {False} S := by
  constructor
  · intro h m hm hF
    exact cast (Set.mem_singleton_iff.1 hF) (h hm)
  · intro h m hm
    by_contra hn
    exact h m hm (Set.mem_singleton_iff.2 (eq_false hn))

variable (R base prem C) in
theorem Dset_eq_excludes (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ Excludes base prem (fun m => R m a) {False} S} := by
  ext S
  exact and_congr_right fun _ => mem_up_fam_iff_excludes R base prem S a

variable (R base prem C) in
theorem mem_min_Dset_iff_isSupport (a : A) (S : Set P') :
    S ∈ Grounds (Dset R base prem C a) C ↔ IsSupport base prem (fun m => R m a) {False} C S := by
  constructor
  · rintro ⟨hSC, ⟨-, hx⟩, hmin⟩
    exact ⟨hSC, (mem_up_fam_iff_excludes R base prem S a).1 hx, fun T hT hTx =>
      hmin T hT ⟨hT.subset.trans hSC, (mem_up_fam_iff_excludes R base prem T a).2 hTx⟩⟩
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, ⟨hSC, (mem_up_fam_iff_excludes R base prem S a).2 hx⟩, fun T hT hTD =>
      hmin T hT ((mem_up_fam_iff_excludes R base prem T a).1 hTD.2)⟩

theorem Dset_upward {a : A} {S T : Set P'} (hST : S ⊆ T) (hTC : T ⊆ C)
    (hS : S ∈ Dset R base prem C a) : T ∈ Dset R base prem C a :=
  ⟨hTC, fun _ hm => hS.2 ⟨hm.1, fun p hp => hm.2 p (hST hp)⟩⟩

theorem D_upward {S T : Set P'} (hST : S ⊆ T) (hTC : T ⊆ C) (hS : S ∈ D R base prem C) :
    T ∈ D R base prem C := by
  obtain ⟨a, ha⟩ := mem_D.1 hS
  exact mem_D.2 ⟨a, Dset_upward hST hTC ha⟩

theorem Min_D_subset : Grounds (D R base prem C) C ⊆ ⋃ a, Grounds (Dset R base prem C a) C := by
  rintro S ⟨hSC, hSD, hmin⟩
  obtain ⟨a, ha⟩ := mem_D.1 hSD
  exact Set.mem_iUnion.2 ⟨a, hSC, ha, fun T hT hTa => hmin T hT (mem_D.2 ⟨a, hTa⟩)⟩

theorem Min_D_subset_Min_union :
    Grounds (D R base prem C) C ⊆ Grounds (⋃ a, Grounds (Dset R base prem C a) C) C := by
  intro S hS
  refine ⟨hS.1, Min_D_subset hS, fun T hT hTU => hS.2.2 T hT ?_⟩
  obtain ⟨a, haT⟩ := Set.mem_iUnion.1 hTU
  exact mem_D.2 ⟨a, haT.2.1⟩

/-- `U` is recovered on `C` from its grounds there. -/
def Recovers (U : Set (Set P')) (C : Set P') : Prop := ∀ S ⊆ C, S ∈ U ↔ ∃ N ∈ Grounds U C, N ⊆ S

theorem recovers_of_minComplete (hc : MinComplete (D R base prem C) C) :
    Recovers (D R base prem C) C := by
  intro S hSC
  constructor
  · intro hS
    obtain ⟨N, hNS, hN⟩ := hc S hSC hS
    exact ⟨N, ⟨hNS.trans hSC, hN⟩, hNS⟩
  · rintro ⟨N, hN, hNS⟩
    exact D_upward hNS hSC hN.2.1

theorem recovers_of_finite (hC : C.Finite) : Recovers (D R base prem C) C :=
  recovers_of_minComplete (minComplete_of_finite _ hC)

end Grounds

/-! ### Realization: every family of upward-closed families is a `Dset` -/

section Realize
variable {A P' : Type} (U : A → Set (Set P'))

theorem realize_up (hU : ∀ a, IsUpperSet (U a)) (S : Set P') (a : A) :
    a ∈ up rR (fam (rBase U) rPrem S) ↔ S ∈ U a := by
  constructor
  · intro h
    by_contra hS
    exact h (show ((a, S) : A × Set P') ∈ fam (rBase U) rPrem S from ⟨hS, fun _ hp => hp⟩) rfl
  · intro hS x hx
    show x.1 ≠ a
    intro he
    apply hx.1
    rw [he]
    exact hU a (fun p hp => hx.2 p hp) hS

theorem realize_Dset (hU : ∀ a, IsUpperSet (U a)) (C : Set P') (a : A) :
    Dset rR (rBase U) rPrem C a = {S | S ⊆ C ∧ S ∈ U a} := by
  ext S
  exact and_congr_right fun _ => realize_up U hU S a

theorem realize_Dset_univ (hU : ∀ a, IsUpperSet (U a)) (a : A) :
    Dset rR (rBase U) rPrem Set.univ a = U a := by
  rw [realize_Dset U hU]
  ext S
  exact ⟨fun h => h.2, fun h => ⟨Set.subset_univ _, h⟩⟩

theorem realize_D_univ (hU : ∀ a, IsUpperSet (U a)) :
    D rR (rBase U) rPrem Set.univ = ⋃ a, U a := by
  unfold D
  simp only [realize_Dset_univ U hU]

end Realize

/-! ### Equal families of minimal members, and no recovery -/

/-- One response, warranted exactly by the infinite premise sets of `ℕ`. -/
def Uinf : Unit → Set (Set ℕ) := fun _ => infSets

theorem Uinf_upper : ∀ a, IsUpperSet (Uinf a) := fun _ => isUpperSet_infSets

theorem D_inf : D rR (rBase Uinf) rPrem Set.univ = infSets := by
  rw [realize_D_univ Uinf Uinf_upper]
  ext S
  simp [Uinf]

theorem recovery_fails_infinite :
    (D rR (rBase Uinf) rPrem Set.univ).Nonempty ∧
      Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ = ∅ ∧
      Grounds (⋃ a, Grounds (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) Set.univ = ∅ ∧
      Set.univ ∈ D rR (rBase Uinf) rPrem Set.univ ∧
      (¬ ∃ N ∈ Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ, N ⊆ Set.univ) ∧
      ¬ Recovers (D rR (rBase Uinf) rPrem Set.univ) Set.univ := by
  have hU : Set.univ ∈ D rR (rBase Uinf) rPrem Set.univ := by
    rw [D_inf]; exact Set.infinite_univ
  have hmin : Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ = ∅ := by
    rw [D_inf]; exact grounds_infSets _
  have hmin' : ∀ a, Grounds (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ = ∅ := by
    intro a; rw [realize_Dset_univ Uinf Uinf_upper]; exact grounds_infSets _
  refine ⟨⟨_, hU⟩, hmin, ?_, hU, ?_, ?_⟩
  · simp only [hmin', Set.iUnion_empty]
    exact Set.eq_empty_iff_forall_notMem.2 fun S hS => hS.2.1
  · rw [hmin]; rintro ⟨N, hN, -⟩; exact hN
  · intro h
    obtain ⟨N, hN, -⟩ := (h Set.univ subset_rfl).1 hU
    rw [hmin] at hN; exact hN

/-! ### The minimal members of the union need not be grounds of `D` -/

/-- `false ↦` infinite sets, `true ↦ {univ}`. -/
def Uneed : Bool → Set (Set ℕ) := fun b => if b then {S | Set.univ ⊆ S} else infSets

theorem Uneed_upper : ∀ a, IsUpperSet (Uneed a) := by
  intro b
  cases b
  · exact isUpperSet_infSets
  · exact fun S T hST hS => hS.trans hST

theorem Min_D_eq_needs_hyp :
    Set.univ ∈ Grounds (⋃ a, Grounds (Dset rR (rBase Uneed) rPrem Set.univ a) Set.univ) Set.univ ∧
      Set.univ ∉ Grounds (D rR (rBase Uneed) rPrem Set.univ) Set.univ := by
  have hD : ∀ a, Dset rR (rBase Uneed) rPrem Set.univ a = Uneed a :=
    realize_Dset_univ Uneed Uneed_upper
  have hT : Set.univ ∈ Grounds (Dset rR (rBase Uneed) rPrem Set.univ true) Set.univ := by
    rw [hD]
    refine ⟨subset_rfl, show Set.univ ⊆ Set.univ from subset_rfl, fun T hT hTU => ?_⟩
    exact (Set.ssubset_iff_subset_ne.1 hT).2 (Set.univ_subset_iff.1 hTU)
  have hF : Grounds (Dset rR (rBase Uneed) rPrem Set.univ false) Set.univ = ∅ := by
    rw [hD]; exact grounds_infSets _
  refine ⟨⟨subset_rfl, Set.mem_iUnion.2 ⟨true, hT⟩, fun T hT hTU => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hTU
    cases b
    · rw [hF] at hb; exact hb
    · rw [hD] at hb
      exact (Set.ssubset_iff_subset_ne.1 hT).2 (Set.univ_subset_iff.1 hb.2.1)
  · rintro ⟨-, -, hmin⟩
    have hsub : Set.univ \ {0} ⊂ (Set.univ : Set ℕ) :=
      Set.sdiff_singleton_ssubset.2 (Set.mem_univ 0)
    apply hmin _ hsub
    rw [mem_D]
    refine ⟨false, ?_⟩
    rw [hD]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

/-! ### The grounds of `D` do not carry the labels -/

namespace LabelLoss

theorem min_principal {α : Type} {K C : Set α} (hK : K ⊆ C) :
    Grounds {S | S ⊆ C ∧ K ⊆ S} C = {K} := by
  ext S
  constructor
  · rintro ⟨-, ⟨-, hKS⟩, hmin⟩
    by_contra hne
    exact hmin K (Set.ssubset_iff_subset_ne.2 ⟨hKS, fun h => hne h.symm⟩) ⟨hK, subset_rfl⟩
  · rintro rfl
    exact ⟨hK, ⟨hK, subset_rfl⟩, fun T hT hTD =>
      (Set.ssubset_iff_subset_ne.1 hT).2 (Set.Subset.antisymm hT.subset hTD.2)⟩

theorem Dset_a (C : Set Prem) :
    Dset R Set.univ prem C .a = {S | S ⊆ C ∧ {Prem.p} ⊆ S} := by
  ext S
  exact and_congr_right fun _ => (Withdrawal.LabelLoss.warrants_a S).trans Set.singleton_subset_iff.symm

theorem Dset_b (C : Set Prem) :
    Dset R Set.univ prem C .b = {S | S ⊆ C ∧ {Prem.p, Prem.q} ⊆ S} := by
  ext S
  refine and_congr_right fun _ => (Withdrawal.LabelLoss.warrants_b S).trans ?_
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]

theorem D_eq (C : Set Prem) : D R Set.univ prem C = Dset R Set.univ prem C .a := by
  ext S
  rw [mem_D]
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact hx
    · exact ⟨hx.1, (Withdrawal.LabelLoss.warrants_a S).2 ((Withdrawal.LabelLoss.warrants_b S).1 hx.2).1⟩
  · exact fun h => ⟨.a, h⟩

theorem support_a (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m .a) {False} Set.univ S ↔ S = {Prem.p} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_a, min_principal (Set.subset_univ _)]
  rfl

theorem support_b (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m .b) {False} Set.univ S ↔ S = {Prem.p, Prem.q} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_b, min_principal (Set.subset_univ _)]
  rfl

theorem min_D (C : Set Prem) (hp : Prem.p ∈ C) :
    Grounds (D R Set.univ prem C) C = {{Prem.p}} := by
  rw [D_eq, Dset_a]
  exact min_principal (Set.singleton_subset_iff.2 hp)

theorem label_loss :
    Grounds (D R Set.univ prem Set.univ) Set.univ = {{Prem.p}} ∧
      Grounds (D R Set.univ prem (Set.univ \ {Prem.q})) (Set.univ \ {Prem.q}) = {{Prem.p}} ∧
      Set.univ ∈ D R Set.univ prem Set.univ ∧
      Set.univ \ {Prem.q} ∈ D R Set.univ prem (Set.univ \ {Prem.q}) ∧
      Set.univ ∈ Dset R Set.univ prem Set.univ .a ∧
      Set.univ \ {Prem.q} ∈ Dset R Set.univ prem (Set.univ \ {Prem.q}) .a ∧
      Set.univ ∈ Dset R Set.univ prem Set.univ .b ∧
      Set.univ \ {Prem.q} ∉ Dset R Set.univ prem (Set.univ \ {Prem.q}) .b := by
  have hpq : Prem.p ∈ (Set.univ \ {Prem.q} : Set Prem) := ⟨trivial, by simp⟩
  have ha : Set.univ \ {Prem.q} ∈ Dset R Set.univ prem (Set.univ \ {Prem.q}) .a := by
    rw [Dset_a]; exact ⟨subset_rfl, Set.singleton_subset_iff.2 hpq⟩
  refine ⟨min_D _ trivial, min_D _ hpq, ?_, ?_, ?_, ha, ?_, ?_⟩
  · rw [D_eq, Dset_a]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [D_eq]; exact ha
  · rw [Dset_a]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [Dset_b]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [Dset_b]
    rintro ⟨-, h⟩
    exact (h (show Prem.q ∈ ({Prem.p, Prem.q} : Set Prem) by simp)).2 rfl

end LabelLoss

/-! ## Same resolving families, same `D`, different responses -/

section SameIssue
variable {M A P' : Type} {base : Set M} {prem : P' → M → Prop}

theorem D_eq_of_sameIssue {R₁ R₂ : M → A → Prop}
    (h : ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R₁ m a) ↔ (∃ a, ∀ m ∈ Δ, R₂ m a)) (C : Set P') :
    D R₁ base prem C = D R₂ base prem C := by
  ext S
  rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
  refine and_congr_right fun _ => ?_
  exact h (fam base prem S) (fun _ hm => hm.1)

theorem up_eq_setOf_Dset (R : M → A → Prop) (C : Set P') {S : Set P'} (hSC : S ⊆ C) :
    up R (fam base prem S) = {a | S ∈ Dset R base prem C a} := by
  ext a
  exact ⟨fun h => ⟨hSC, h⟩, fun h => h.2⟩

theorem up_eq_of_Dset_eq {R₁ R₂ : M → A → Prop} {C : Set P'}
    (h : ∀ a, Dset R₁ base prem C a = Dset R₂ base prem C a) {S : Set P'} (hSC : S ⊆ C) :
    up R₁ (fam base prem S) = up R₂ (fam base prem S) := by
  rw [up_eq_setOf_Dset R₁ C hSC, up_eq_setOf_Dset R₂ C hSC]
  simp only [h]

theorem up_eq_of_minDset (R : M → A → Prop) {C : Set P'}
    (hc : ∀ a, MinComplete (Dset R base prem C a) C) {S : Set P'} (hSC : S ⊆ C) :
    up R (fam base prem S) = {a | ∃ N ∈ Grounds (Dset R base prem C a) C, N ⊆ S} := by
  ext a
  constructor
  · intro h
    obtain ⟨N, hNS, hN⟩ := hc a S hSC ⟨hSC, h⟩
    exact ⟨N, ⟨hNS.trans hSC, hN⟩, hNS⟩
  · rintro ⟨N, hN, hNS⟩
    exact (Dset_upward hNS hSC hN.2.1).2

theorem up_eq_of_minDset_eq {R₁ R₂ : M → A → Prop} {C : Set P'}
    (hc₁ : ∀ a, MinComplete (Dset R₁ base prem C a) C)
    (hc₂ : ∀ a, MinComplete (Dset R₂ base prem C a) C)
    (h : ∀ a, Grounds (Dset R₁ base prem C a) C = Grounds (Dset R₂ base prem C a) C)
    {S : Set P'} (hSC : S ⊆ C) :
    up R₁ (fam base prem S) = up R₂ (fam base prem S) := by
  rw [up_eq_of_minDset R₁ hc₁ hSC, up_eq_of_minDset R₂ hc₂ hSC]
  simp only [h]

end SameIssue

namespace SameIssue

open LabelLoss

theorem sameIssue :
    ∀ Δ ⊆ (Set.univ : Set (Bool × Bool)),
      (∃ x, ∀ m ∈ Δ, LabelLoss.R m x) ↔ (∃ x, ∀ m ∈ Δ, R' m x) := by
  intro Δ _
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨match x with | .a => .b | .b => .a, fun m hm => by cases x <;> exact hx m hm⟩
  · rintro ⟨x, hx⟩
    exact ⟨match x with | .a => .b | .b => .a, fun m hm => by cases x <;> exact hx m hm⟩

theorem D_same (C : Set Prem) : D LabelLoss.R Set.univ prem C = D R' Set.univ prem C :=
  D_eq_of_sameIssue sameIssue C

theorem Dset_R'_a (C : Set Prem) :
    Dset R' Set.univ prem C .a = Dset LabelLoss.R Set.univ prem C .b := rfl

theorem different_answers :
    (∀ C : Set Prem, D LabelLoss.R Set.univ prem C = D R' Set.univ prem C) ∧
      (Set.univ ∈ Dset LabelLoss.R Set.univ prem Set.univ .a ∧
        Set.univ \ {Prem.q} ∈ Dset LabelLoss.R Set.univ prem (Set.univ \ {Prem.q}) .a) ∧
      (Set.univ ∈ Dset R' Set.univ prem Set.univ .a ∧
        Set.univ \ {Prem.q} ∉ Dset R' Set.univ prem (Set.univ \ {Prem.q}) .a) ∧
      Dset LabelLoss.R Set.univ prem Set.univ .a ≠ Dset R' Set.univ prem Set.univ .a := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := label_loss
  refine ⟨D_same, ⟨h1, h2⟩, ⟨h3, h4⟩, fun h => ?_⟩
  have : ({Prem.p} : Set Prem) ∈ Dset R' Set.univ prem Set.univ .a := by
    rw [← h, Dset_a]; exact ⟨Set.subset_univ _, subset_rfl⟩
  rw [Dset_R'_a, Dset_b] at this
  have hq := this.2 (show Prem.q ∈ ({Prem.p, Prem.q} : Set Prem) by simp)
  simp at hq

end SameIssue

end Cascade.Support.Grounds
