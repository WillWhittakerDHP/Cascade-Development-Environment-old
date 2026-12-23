import CascadeMemory.Support.Grounds.Grounds

open Cascade.Withdrawal (LabelLoss.R rBase rPrem rR)
open Cascade.Withdrawal.LabelLoss (Prem Prem.q R Resp prem)

/-!
# When the minimal members of the labelled families are the grounds of `D`

`Hstar` says that every resolving subset of the catalogue contains a ground of some response.  It is the same as
recovery of `D` from the labelled grounds (`Hstar_iff_labelled_recovery`), and it makes the grounds of `D` the minimal
members among the grounds of all responses (`Min_D_eq_of_Hstar`).  It follows from completeness of `D`
(`Hstar_of_minComplete`) and from completeness of every `Dset a` (`Hstar_of_each`), and it can hold where both fail
(`Uh_Hstar_neither`).  It is not necessary for the equality of the two families, which can hold where `Hstar` fails too
(`Uinf_neither_but_eq`).

`flat_keeps_both` gives a second demand with the same `D` as `LabelLoss.R` that keeps a response `R` loses.
-/

namespace Cascade.Support.Grounds.Limits

open _root_.Organization.Incidence Cascade.Support Inquiry.RestrictionFutures.MeetFutures Grounds
open Cascade.Withdrawal (IsGround Grounds MinComplete not_isGround_infSets)

section Hstar
variable {M A P' : Type} {R : M → A → Prop} {base : Set M} {prem : P' → M → Prop} {C : Set P'}

variable (R base prem C) in
/-- Every resolving `T ⊆ C` contains a ground of some response. -/
def Hstar : Prop :=
  ∀ T ⊆ C, T ∈ D R base prem C → ∃ N ∈ ⋃ a, Grounds (Dset R base prem C a) C, N ⊆ T

theorem Hstar_of_minComplete (hc : MinComplete (D R base prem C) C) : Hstar R base prem C := by
  intro T hT hTD
  obtain ⟨N, hNT, hN⟩ := hc T hT hTD
  exact ⟨N, Min_D_subset ⟨hNT.trans hT, hN⟩, hNT⟩

theorem Hstar_of_each (hc : ∀ a, MinComplete (Dset R base prem C a) C) : Hstar R base prem C := by
  intro T hT hTD
  obtain ⟨a, ha⟩ := mem_D.1 hTD
  obtain ⟨N, hNT, hN⟩ := hc a T hT ha
  exact ⟨N, Set.mem_iUnion.2 ⟨a, hNT.trans hT, hN⟩, hNT⟩

theorem Min_D_eq_of_Hstar (h : Hstar R base prem C) :
    Grounds (D R base prem C) C = Grounds (⋃ a, Grounds (Dset R base prem C a) C) C := by
  refine Set.Subset.antisymm Min_D_subset_Min_union ?_
  rintro S ⟨hSC, hSU, hmin⟩
  obtain ⟨a, haS⟩ := Set.mem_iUnion.1 hSU
  refine ⟨hSC, mem_D.2 ⟨a, haS.2.1⟩, fun T hT hTD => ?_⟩
  obtain ⟨N, hNU, hNT⟩ := h T (hT.subset.trans hSC) hTD
  exact hmin N (hNT.trans_ssubset hT) hNU

theorem Hstar_iff_labelled_recovery :
    Hstar R base prem C ↔ ∀ S ⊆ C,
      (S ∈ D R base prem C ↔ ∃ a, ∃ N ∈ Grounds (Dset R base prem C a) C, N ⊆ S) := by
  constructor
  · intro h S hSC
    refine ⟨fun hS => ?_, fun ⟨a, N, hN, hNS⟩ => mem_D.2 ⟨a, Dset_upward hNS hSC hN.2.1⟩⟩
    obtain ⟨N, hNU, hNS⟩ := h S hSC hS
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hNU
    exact ⟨a, N, ha, hNS⟩
  · intro h T hT hTD
    obtain ⟨a, N, hN, hNT⟩ := (h T hT).1 hTD
    exact ⟨N, Set.mem_iUnion.2 ⟨a, hN⟩, hNT⟩

end Hstar

theorem Uinf_neither_but_eq :
    ¬ MinComplete (D rR (rBase Uinf) rPrem Set.univ) Set.univ ∧
      ¬ (∀ a, MinComplete (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) ∧
      ¬ Hstar rR (rBase Uinf) rPrem Set.univ ∧
      Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ =
        Grounds (⋃ a, Grounds (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) Set.univ := by
  obtain ⟨-, h1, h2, hU, -, hrec⟩ := recovery_fails_infinite
  refine ⟨fun hc => hrec (recovers_of_minComplete hc), fun hc => ?_, fun h => ?_, h1.trans h2.symm⟩
  · obtain ⟨N, -, hN⟩ := hc () Set.univ subset_rfl
      (by rw [realize_Dset_univ Uinf Uinf_upper]; exact Set.infinite_univ)
    rw [realize_Dset_univ Uinf Uinf_upper] at hN
    exact not_isGround_infSets N hN
  · obtain ⟨N, hN, -⟩ := h Set.univ subset_rfl hU
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hN
    rw [realize_Dset_univ Uinf Uinf_upper] at ha
    exact not_isGround_infSets N ha.2

/-- `none ↦` sets containing some tail; `some n ↦` sets containing the tail `[n, ∞)`. -/
def Uh : Option ℕ → Set (Set ℕ)
  | none => {S | ∃ n, Set.Ici n ⊆ S}
  | some n => {S | Set.Ici n ⊆ S}

theorem Uh_upper : ∀ a, IsUpperSet (Uh a) := by
  intro a
  cases a with
  | none => exact fun S T hST ⟨n, hn⟩ => ⟨n, hn.trans hST⟩
  | some n => exact fun S T hST hS => hS.trans hST

theorem Uh_Dset (a : Option ℕ) : Dset rR (rBase Uh) rPrem Set.univ a = Uh a :=
  realize_Dset_univ Uh Uh_upper a

theorem Uh_tail_min (n : ℕ) : IsGround (Uh (some n)) (Set.Ici n) :=
  ⟨show Set.Ici n ⊆ Set.Ici n from subset_rfl, fun V hV hVU => (Set.ssubset_iff_subset_ne.1 hV).2
    (Set.Subset.antisymm hV.subset hVU)⟩

theorem Uh_none_noMin (S : Set ℕ) : ¬ IsGround (Uh none) S := by
  rintro ⟨⟨n, hn⟩, hmin⟩
  have hnS : n ∈ S := hn (Set.mem_Ici.2 le_rfl)
  apply hmin (S \ {n}) (Set.sdiff_singleton_ssubset.2 hnS)
  refine ⟨n + 1, fun k hk => ⟨hn (Set.mem_Ici.2 (Nat.le_of_succ_le hk)), fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff] at h; subst h; exact absurd (Set.mem_Ici.1 hk) (by omega)

theorem Uh_D (S : Set ℕ) : S ∈ D rR (rBase Uh) rPrem Set.univ ↔ ∃ n, Set.Ici n ⊆ S := by
  rw [mem_D]
  constructor
  · rintro ⟨a, ha⟩
    rw [Uh_Dset] at ha
    cases a with
    | none => exact ha
    | some n => exact ⟨n, ha⟩
  · intro h; exact ⟨none, by rw [Uh_Dset]; exact h⟩

theorem Uh_Hstar_neither :
    Hstar rR (rBase Uh) rPrem Set.univ ∧
      ¬ MinComplete (D rR (rBase Uh) rPrem Set.univ) Set.univ ∧
      ¬ (∀ a, MinComplete (Dset rR (rBase Uh) rPrem Set.univ a) Set.univ) := by
  refine ⟨fun T _ hTD => ?_, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨n, hn⟩ := (Uh_D T).1 hTD
    refine ⟨Set.Ici n, Set.mem_iUnion.2 ⟨some n, Set.subset_univ _, ?_⟩, hn⟩
    rw [Uh_Dset]; exact Uh_tail_min n
  · obtain ⟨S, -, hS, hmin⟩ := hc Set.univ subset_rfl ((Uh_D _).2 ⟨0, Set.subset_univ _⟩)
    apply Uh_none_noMin S
    refine ⟨(Uh_D S).1 hS, fun T hT hTU => hmin T hT ((Uh_D T).2 hTU)⟩
  · obtain ⟨S, -, hS⟩ := hc none Set.univ subset_rfl
      (by rw [Uh_Dset]; exact ⟨0, Set.subset_univ _⟩)
    rw [Uh_Dset] at hS
    exact Uh_none_noMin S hS

/-! ### Same `D`, and no exchange of labels -/

open LabelLoss in
/-- Both responses acceptable exactly where `p` holds. -/
def Rflat : Bool × Bool → Resp → Prop := fun m _ => m.1 = true

open LabelLoss in
theorem flat_sameIssue :
    ∀ Δ ⊆ (Set.univ : Set (Bool × Bool)),
      (∃ x, ∀ m ∈ Δ, LabelLoss.R m x) ↔ (∃ x, ∀ m ∈ Δ, Rflat m x) := by
  intro Δ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨.a, fun m hm => ?_⟩
    cases x
    · exact hx m hm
    · exact (hx m hm).1
  · rintro ⟨x, hx⟩
    exact ⟨.a, fun m hm => hx m hm⟩

open LabelLoss in
theorem flat_keeps_both :
    (∀ C : Set Prem, D LabelLoss.R Set.univ prem C = D Rflat Set.univ prem C) ∧
      Set.univ \ {Prem.q} ∈ Dset Rflat Set.univ prem (Set.univ \ {Prem.q}) .b ∧
      Set.univ \ {Prem.q} ∉ Dset LabelLoss.R Set.univ prem (Set.univ \ {Prem.q}) .b := by
  refine ⟨fun C => D_eq_of_sameIssue flat_sameIssue C, ⟨subset_rfl, fun m hm => ?_⟩,
    LabelLoss.label_loss.2.2.2.2.2.2.2⟩
  exact hm.2 .p ⟨trivial, by simp⟩

end Cascade.Support.Grounds.Limits
