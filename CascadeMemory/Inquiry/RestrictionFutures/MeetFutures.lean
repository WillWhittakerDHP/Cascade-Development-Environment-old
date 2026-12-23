import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Withdrawal.Core
import CascadeMemory.Withdrawal.Infinite

open Cascade.Withdrawal (IsGround Grounds SameFuture infSets isUpperSet_infSets grounds_infSets)


/-!
# Boundary cases of futures under restriction, and duality on a finite carrier

For a family `U : Set (Set α)`, `Cascade.Withdrawal.SameFuture U Γ Γ'` says that every meet leaves `Γ` and `Γ'` both in
`U` or both outside.  It is the coarsest meet-stable, membership-preserving relation (`le_sameFuture`) and determines
the minimal elements with no hypothesis (`SameFuture.grounds_eq`); the converse holds for upward-closed families on complete
sets (`sameFuture_iff_grounds_eq`, from the one-sided `future_le_iff_grounds_subset`).  Restriction futures are that
relation at an issue (`RestrictionFutures.lean`), withdrawal futures that relation at the excluding catalogues
(`Withdrawal/Survival/Futures.lean`).

* The converse needs completeness (`grounds_eq_not_sameFuture_of_no_ground`, `infSets_counterexample`) and upward
  closure (`upper_needed`).
* On a finite carrier an upward-closed family is determined by its minimal members, and also by its maximal non-members
  `IsMaxOut U` (`mem_iff_exists_min`, `mem_iff_forall_maxOut`, `min_eq_iff_maxOut_eq`).
-/

namespace Cascade.Inquiry.RestrictionFutures.MeetFutures

section General

variable {α : Type}

/-- `IsGround` agrees with Mathlib's `Minimal`. -/
theorem isGround_iff_minimal (U : Set (Set α)) (S : Set α) :
    IsGround U S ↔ Minimal (· ∈ U) S := by
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT hTS => ?_⟩
    by_contra hST
    exact hmin T (Set.ssubset_iff_subset_ne.2 ⟨hTS, fun e => hST (e ▸ subset_rfl)⟩) hT
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun T hT hTU => hT.2 (hmin hTU hT.1)⟩

/-- General shape of every finiteness counterexample: if `U` has no minimal element inside `Γ` or
`Γ'`, and `Γ ∈ U`, `Γ' ∉ U`, then `Grounds` agrees but `SameFuture` fails. -/
theorem grounds_eq_not_sameFuture_of_no_ground {U : Set (Set α)} {Γ Γ' : Set α}
    (h₁ : Grounds U Γ = ∅) (h₂ : Grounds U Γ' = ∅) (hΓ : Γ ∈ U) (hΓ' : Γ' ∉ U) :
    Grounds U Γ = Grounds U Γ' ∧ ¬ SameFuture U Γ Γ' :=
  ⟨h₁.trans h₂.symm, fun h => hΓ' (h.mem_iff.1 hΓ)⟩

end General

/-! ### Completeness and upward closure are needed for the converse -/

/-- The converse needs completeness: neither set contains a minimal element.  Since `∅` is finite, finiteness of one
side does not suffice. -/
theorem infSets_counterexample :
    IsUpperSet infSets ∧ Grounds infSets Set.univ = Grounds infSets ∅ ∧ (∅ : Set ℕ).Finite ∧
      ¬ SameFuture infSets Set.univ ∅ := by
  obtain ⟨h1, h2⟩ := grounds_eq_not_sameFuture_of_no_ground (grounds_infSets Set.univ) (grounds_infSets ∅)
    (show (Set.univ : Set ℕ) ∈ infSets from Set.infinite_univ)
    (show (∅ : Set ℕ) ∉ infSets from fun h => h Set.finite_empty)
  exact ⟨isUpperSet_infSets, h1, Set.finite_empty, h2⟩

/-- The converse needs upward closure, even for finite sets: `{true}` and `univ` have the same `Grounds`, namely
`{{true}}`, but `univ ∉ U`. -/
theorem upper_needed :
    ¬ IsUpperSet ({{true}} : Set (Set Bool)) ∧
    Grounds ({{true}} : Set (Set Bool)) {true} = Grounds {{true}} Set.univ ∧
      ¬ SameFuture ({{true}} : Set (Set Bool)) {true} Set.univ := by
  have huniv : (Set.univ : Set Bool) ≠ {true} := fun h => by
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  refine ⟨fun h => huniv (h (Set.subset_univ {true}) rfl), ?_, fun h => ?_⟩
  · ext S
    simp only [Grounds, Set.mem_ofPred_eq, Set.subset_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(Set.mem_singleton_iff.1 h.1).le, h⟩
  · have := h.mem_iff.1 rfl
    exact huniv this

/-! ## Duality on a finite carrier: minimal members versus maximal non-members -/

section Duality

variable {α : Type}

/-- `M` is a maximal non-member of `U`. -/
def IsMaxOut (U : Set (Set α)) (M : Set α) : Prop := M ∉ U ∧ ∀ T, M ⊂ T → T ∈ U

theorem exists_maxOut_ge [Finite α] (U : Set (Set α)) {T : Set α} (hT : T ∉ U) :
    ∃ M, T ⊆ M ∧ IsMaxOut U M := by
  obtain ⟨M, ⟨hTM, hMU⟩, hmax⟩ :=
    (wellFounded_gt (α := Set α)).has_min {M | T ⊆ M ∧ M ∉ U} ⟨T, subset_rfl, hT⟩
  refine ⟨M, hTM, hMU, fun V hV => ?_⟩
  by_contra hVU
  exact hmax V ⟨hTM.trans hV.subset, hVU⟩ hV

theorem mem_iff_exists_min [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∈ U ↔ ∃ S, IsGround U S ∧ S ⊆ T :=
  ⟨fun hT => let ⟨S, hS, hm⟩ := Cascade.Withdrawal.exists_ground_of_finite U (Set.toFinite T) hT; ⟨S, hm, hS⟩,
   fun ⟨_, hS, hST⟩ => hup hST hS.1⟩

/-- `T ∈ U` iff `T` lies in no maximal non-member, that is, meets the complement of each (blocker or transversal
form). -/
theorem mem_iff_forall_maxOut [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∈ U ↔ ∀ M, IsMaxOut U M → (T ∩ Mᶜ).Nonempty := by
  constructor
  · intro hT M hM
    by_contra hne
    apply hM.1
    refine hup (fun x hx => ?_) hT
    by_contra hxM
    exact hne ⟨x, hx, hxM⟩
  · intro h
    by_contra hT
    obtain ⟨M, hTM, hM⟩ := exists_maxOut_ge U hT
    obtain ⟨x, hx, hxM⟩ := h M hM
    exact hxM (hTM hx)

theorem not_mem_iff_forall_min [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∉ U ↔ ∀ S, IsGround U S → ¬ S ⊆ T := by
  rw [mem_iff_exists_min hup]; push Not; rfl

theorem min_eq_iff_maxOut_eq [Finite α] {U V : Set (Set α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, IsGround U S ↔ IsGround V S) ↔ U = V) ∧ ((∀ M, IsMaxOut U M ↔ IsMaxOut V M) ↔ U = V) := by
  refine ⟨⟨fun h => ?_, fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨fun h => ?_, fun h => h ▸ fun _ => Iff.rfl⟩⟩
  · ext T; rw [mem_iff_exists_min hU, mem_iff_exists_min hV]
    exact exists_congr fun S => by rw [h S]
  · ext T; rw [mem_iff_forall_maxOut hU, mem_iff_forall_maxOut hV]
    exact forall_congr' fun M => by rw [h M]

end Duality

/-! ## The two finiteness counterexamples are one -/

namespace Restriction

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures

variable {W : Type}

/-- `finIssue` is the complement of `infSets`. -/
theorem finIssue_compl : (finIssue : Set (Set ℕ))ᶜ = infSets := by
  ext s; simp [finIssue, infSets]


end Restriction

end Cascade.Inquiry.RestrictionFutures.MeetFutures
