import CascadeMemory.Support.Grounds.Limits.Withdrawal
import CascadeMemory.Support.Resolution.Limits.ObstructionCatalogue

set_option autoImplicit false

/-! What the family `D` of resolving premise sets determines: when two demands share it, when its
minimal members are those of the per-response families, when resolution survives a withdrawal, and
that it does not say which premise sets warrant a common response. -/

namespace Cascade.Support.Grounds

open _root_.Organization.Incidence Cascade.Support Limits
open Cascade.Withdrawal (Grounds)
open Cascade.Withdrawal.LabelLoss (Prem Resp prem)

section
variable {M A A' P : Type} {R : M → A → Prop} {base : Set M}

theorem forall_D_eq_iff_sameIssue {R' : M → A' → Prop} :
    (∀ pr : Unit → M → Prop, D R base pr Set.univ = D R' base pr Set.univ) ↔
      ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R m a) ↔ ∃ a, ∀ m ∈ Δ, R' m a := by
  constructor
  · intro h Δ hΔ
    have hfam : fam base (fun (_ : Unit) m => m ∈ Δ) Set.univ = Δ :=
      Set.ext fun m => ⟨fun hm => hm.2 () trivial, fun hm => ⟨hΔ hm, fun _ _ => hm⟩⟩
    have hU := Set.ext_iff.1 (h fun _ m => m ∈ Δ) Set.univ
    simp only [mem_D_iff_nonempty, hfam, Set.subset_univ, true_and] at hU
    exact hU
  · intro h pr
    ext S
    rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
    exact and_congr_right fun _ => h _ fun _ hm => hm.1

variable {pr : P → M → Prop} {C : Set P}

theorem Min_D_eq_iff :
    Grounds (D R base pr C) C = Grounds (⋃ a, Grounds (Dset R base pr C a) C) C ↔
      ∀ S ∈ Grounds (⋃ a, Grounds (Dset R base pr C a) C) C, ∀ T ⊂ S, T ∈ D R base pr C →
        ∃ N ∈ ⋃ a, Grounds (Dset R base pr C a) C, N ⊆ T := by
  constructor
  · intro h S hS T hT hTD
    exact ((h ▸ hS : S ∈ Grounds (D R base pr C) C).2.2 T hT hTD).elim
  · refine fun h => Min_D_subset_Min_union.antisymm fun S hS => ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hS.2.1
    refine ⟨hS.1, mem_D.2 ⟨a, ha.2.1⟩, fun T hT hTD => ?_⟩
    obtain ⟨N, hN, hNT⟩ := h S hS T hT hTD
    exact hS.2.2 N (hNT.trans_ssubset hT) hN

theorem withdraw_resolves_iff_of_Hstar (h : Hstar R base pr C) (Y : Set P) :
    C \ Y ∈ D R base pr (C \ Y) ↔ ∃ a, ∃ N ∈ Grounds (Dset R base pr C a) C, Disjoint N Y := by
  rw [Withdrawal.truncate_D Set.sdiff_subset, and_iff_right subset_rfl,
    Hstar_iff_labelled_recovery.1 h _ Set.sdiff_subset]
  exact exists_congr fun a => exists_congr fun N => and_congr_right fun hN =>
    Set.subset_sdiff.trans (and_iff_right hN.1)

end

/-- Which premise sets warrant a common response lies strictly between the labelled family
`a ↦ Dset a` and `D`. The labelled family determines it and it determines `D`; by
`common_warrant_congr` it is the same for the two demands of `flat_keeps_both`, whose labelled
families differ, and here it differs between two demands with one `D`: after withdrawing `p` some
response warranted by `{p}` is still warranted under the second demand and none under the first. -/
theorem common_warrant_not_of_D :
    let R₁ : Bool × Bool → Resp → Prop := fun m x => match x with
      | .a => m.1 = true
      | .b => m.2 = true
    let R₂ : Bool × Bool → Resp → Prop := fun m _ => m.1 = true ∨ m.2 = true
    (∀ C, D R₁ Set.univ prem C = D R₂ Set.univ prem C) ∧
      (¬ ∃ x, {.p} ∈ Dset R₁ Set.univ prem Set.univ x ∧
        Set.univ \ {.p} ∈ Dset R₁ Set.univ prem Set.univ x) ∧
      ∃ x, {.p} ∈ Dset R₂ Set.univ prem Set.univ x ∧
        Set.univ \ {.p} ∈ Dset R₂ Set.univ prem Set.univ x := by
  intro R₁ R₂
  refine ⟨fun C => Set.ext fun S => ?_, ?_, .a, ⟨Set.subset_univ _, fun m hm => .inl (hm.2 .p rfl)⟩,
    Set.subset_univ _, fun m hm => .inr (hm.2 .q ⟨trivial, nofun⟩)⟩
  · rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x | x, hx⟩
      exacts [⟨.a, fun m hm => .inl (hx hm)⟩, ⟨.a, fun m hm => .inr (hx hm)⟩]
    · rintro ⟨x, hx⟩
      by_cases hp : Prem.p ∈ S
      · exact ⟨.a, fun m hm => hm.2 .p hp⟩
      by_cases hq : Prem.q ∈ S
      · exact ⟨.b, fun m hm => hm.2 .q hq⟩
      have : R₂ (false, false) x := hx ⟨trivial, fun r hr => by cases r <;> contradiction⟩
      simp [R₂] at this
  · rintro ⟨x | x, hp, hq⟩
    · have : R₁ (false, true) .a :=
        hq.2 ⟨trivial, fun r hr => by cases r; exacts [(hr.2 rfl).elim, rfl]⟩
      simp [R₁] at this
    · have : R₁ (true, false) .b := hp.2 ⟨trivial, fun r hr => by cases hr; rfl⟩
      simp [R₁] at this

end Cascade.Support.Grounds
