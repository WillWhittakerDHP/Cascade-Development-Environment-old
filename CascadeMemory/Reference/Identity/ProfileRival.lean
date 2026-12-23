import Cascade.Answer.Field
import Cascade.Family
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import Mathlib.Data.Fintype.Basic
import Organization.Incidence

/-!
# Record profiles, joint realizability and identity

The profile of a case is the set of records it satisfies.

* Two cases have one profile iff they satisfy the same records (`profile_eq_iff`), and profiles are injective on a
  family iff the records separate it (`profile_injOn_iff_separates`).
* A set of records can be realized pair by pair and not jointly (`triangle_pairwise_not_joint`).
* Two bodies with the same attribute records have one profile (`twins_collapse`).  With the records "this is body `b`"
  added the two are separated, and only by such records (`identity_records_separate`).  Records of position separate
  twins and name neither (`position_records` in `PositionRecords.lean`).
* A question is free of the profile exactly when two cases that no record separates answer it differently
  (`profile_free_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.ProfileRival

open Cascade.Answer Cascade.Family
open _root_.Organization.Incidence (wholesOf)

section Profile
variable {M R : Type}

/-! The profile of a case `m` is `Organization.Incidence.wholesOf sat m`, the set `{r | sat m r}` of records it
satisfies. -/

theorem profile_eq_iff (sat : M → R → Prop) (m m' : M) :
    wholesOf sat m = wholesOf sat m' ↔ ∀ r, sat m r ↔ sat m' r := by
  constructor
  · intro h r; exact Set.ext_iff.1 h r
  · intro h; ext r; exact h r

/-- Records separate the family. -/
def Separates (sat : M → R → Prop) (Γ : Set M) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, m ≠ m' → ∃ r, ¬ (sat m r ↔ sat m' r)

theorem profile_injOn_iff_separates (sat : M → R → Prop) (Γ : Set M) :
    Set.InjOn (wholesOf sat) Γ ↔ Separates sat Γ := by
  constructor
  · intro h m hm m' hm' hne
    by_contra hn
    push Not at hn
    exact hne (h hm hm' ((profile_eq_iff sat m m').2 hn))
  · intro h m hm m' hm' e
    by_contra hne
    obtain ⟨r, hr⟩ := h m hm m' hm' hne
    exact hr ((profile_eq_iff sat m m').1 e r)

/-- A set of records is **jointly realized** on `Γ`. -/
def JointlyRealized (sat : M → R → Prop) (Γ : Set M) (S : Set R) : Prop := ∃ m ∈ Γ, ∀ r ∈ S, sat m r

/-- A set of records is **pairwise realized** on `Γ`. -/
def PairwiseRealized (sat : M → R → Prop) (Γ : Set M) (S : Set R) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, ∃ m ∈ Γ, sat m r ∧ sat m r'

theorem triangle_pairwise_not_joint :
    PairwiseRealized (fun (m r : Fin 3) => r ≠ m) Set.univ Set.univ ∧
      ¬ JointlyRealized (fun (m r : Fin 3) => r ≠ m) Set.univ Set.univ := by
  refine ⟨fun r _ r' _ => ?_, fun ⟨m, _, h⟩ => h m trivial rfl⟩
  revert r r'
  decide

theorem profile_free_iff {A : Type} (sat : M → R → Prop) (Γ : Set M) (q : M → A) :
    Kinds.DegreesOfFreedom.FreeOf Γ q (wholesOf sat) ↔ ∃ m ∈ Γ, ∃ m' ∈ Γ, (∀ r, sat m r ↔ sat m' r) ∧ q m ≠ q m' := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩; exact ⟨m, hm, m', hm', (profile_eq_iff sat m m').1 e, hne⟩
  · rintro ⟨m, hm, m', hm', e, hne⟩; exact ⟨m, hm, m', hm', (profile_eq_iff sat m m').2 e, hne⟩

end Profile

/-! ## Identity in the profile account -/

section Twins

/-- Records about two bodies: attribute records, and identity records "this is body `b`". -/
inductive TRec where
  | attr (a : Fin 2) (v : Bool)
  | isBody (b : Fin 2)

/-- Two bodies with identical attributes. -/
def twinAttr (_ : Fin 2) (a : Fin 2) : Bool := a == 0

/-- Satisfaction of attribute records only. -/
def satAttr (m : Fin 2) : TRec → Prop
  | .attr a v => twinAttr m a = v
  | .isBody _ => False

/-- Satisfaction including identity records. -/
def satAll (m : Fin 2) : TRec → Prop
  | .attr a v => twinAttr m a = v
  | .isBody b => m = b

theorem twins_collapse : wholesOf satAttr 0 = wholesOf satAttr 1 := by
  ext r; cases r <;> simp [wholesOf, satAttr, twinAttr]

theorem identity_records_separate :
    Separates satAll Set.univ ∧ ∀ r : TRec, ¬ (satAll 0 r ↔ satAll 1 r) → ∃ b, r = .isBody b := by
  refine ⟨fun m _ m' _ hne => ⟨.isBody m, by simp [satAll, Ne.symm hne]⟩, fun r hr => ?_⟩
  cases r with
  | attr a v => exact absurd (by simp [satAll, twinAttr]) hr
  | isBody b => exact ⟨b, rfl⟩

end Twins

end Cascade.Reference.Identity.ProfileRival
