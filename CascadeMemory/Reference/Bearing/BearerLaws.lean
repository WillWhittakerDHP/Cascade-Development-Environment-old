import Cascade.Answer.Field

/-!
# Laws about possible, included and exact bearers

An account `ω` has a situation `world ω` and a set of subjects `subj ω` for one occurrence.  The theorems say when a
law about the subjects, assumed for every account of a family, holds of a given set `T` of bearers.

* `member_law_worldfree`: if the attribute read at a bearer does not depend on the situation, a law about each subject
  holds of every possible bearer.
* `Examples.Dependent`: two families with the same possible bearers satisfy one law about each subject, whose
  attribute depends on the situation; for one bearer the law is open in the first (`alternatives_mixed`) and settled
  in the second (`joint_entailed`).
* `member_transfer_of_subset`: over a nonempty family, a law about each subject transfers to `T` if every account
  includes `T`.
* `collective_transfer_of_eq`: over a nonempty family, a law about the set of subjects transfers to `T` if every
  account has exactly `T`; the law and its conclusion are then equivalent (`collective_law_iff_conclusion`).
  Inclusion of `T` is not enough (`Examples.Collective.inclusion_fails`).
-/

namespace Cascade.Reference.Bearing
open Cascade.Answer

variable {Ω W C A : Type}

theorem member_law_worldfree (F : Set Ω) (subj : Ω → Set C) (q : C → A) (L : A → Prop)
    (h : ∀ ω ∈ F, ∀ b ∈ subj ω, L (q b)) : ∀ b, (∃ ω ∈ F, b ∈ subj ω) → L (q b) :=
  fun b ⟨ω, hω, hb⟩ => h ω hω b hb

theorem member_transfer_of_subset (F : Set Ω) (hne : F.Nonempty) (world : Ω → W) (subj : Ω → Set C)
    (Q : W → C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, T ⊆ subj ω)
    (h : ∀ ω ∈ F, ∀ b ∈ subj ω, L (Q (world ω) b)) :
    Field.Determined F (fun ω => ∀ b ∈ T, L (Q (world ω) b)) True :=
  ⟨hne, fun ω hω => eq_true fun b hb => h ω hω b (hT ω hω hb)⟩

theorem collective_transfer_of_eq (F : Set Ω) (hne : F.Nonempty) (world : Ω → W) (subj : Ω → Set C)
    (Qc : W → Set C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, subj ω = T)
    (h : ∀ ω ∈ F, L (Qc (world ω) (subj ω))) :
    Field.Determined F (fun ω => L (Qc (world ω) T)) True :=
  ⟨hne, fun ω hω => eq_true (hT ω hω ▸ h ω hω)⟩

theorem collective_law_iff_conclusion (F : Set Ω) (world : Ω → W) (subj : Ω → Set C)
    (Qc : W → Set C → A) (L : A → Prop) (T : Set C) (hT : ∀ ω ∈ F, subj ω = T) :
    (∀ ω ∈ F, L (Qc (world ω) (subj ω))) ↔ ∀ ω ∈ F, L (Qc (world ω) T) :=
  forall₂_congr fun ω hω => by rw [hT ω hω]

/-! ## An attribute that depends on the situation -/

namespace Examples.Dependent

/-- An account: its bearers (a set of two candidates, `false` = a, `true` = b) and its situation. -/
abbrev Acc := Set Bool × Bool

/-- The attribute at a bearer: holds in situation `true`, and of candidate b in any situation. -/
def Q : Bool → Bool → Prop := fun w c => w = true ∨ c = true

/-- Alternatives: "a alone, in situation true" or "b alone, in situation false". -/
def alt : Set Acc := {ω | ω = ({false}, true) ∨ ω = ({true}, false)}

/-- Joint: "a and b together, in situation true". -/
def joint : Set Acc := {ω | ω = (Set.univ, true)}

theorem law_alt : ∀ ω ∈ alt, ∀ c ∈ ω.1, Q ω.2 c := by
  rintro ω (rfl | rfl) c hc
  · exact Or.inl rfl
  · exact Or.inr hc

theorem law_joint : ∀ ω ∈ joint, ∀ c ∈ ω.1, Q ω.2 c := by
  rintro ω rfl c -
  exact Or.inl rfl

theorem same_possible (c : Bool) : (∃ ω ∈ alt, c ∈ ω.1) ↔ ∃ ω ∈ joint, c ∈ ω.1 := by
  constructor
  · exact fun _ => ⟨(Set.univ, true), rfl, trivial⟩
  · intro _
    cases c
    · exact ⟨({false}, true), Or.inl rfl, rfl⟩
    · exact ⟨({true}, false), Or.inr rfl, rfl⟩

theorem alternatives_mixed : Field.Underdetermined alt (fun ω : Acc => Q ω.2 false) := by
  refine ⟨({false}, true), Or.inl rfl, ({true}, false), Or.inr rfl, ?_⟩
  have h1 : Q true false = True := eq_true (Or.inl rfl)
  have h2 : Q false false = False := eq_false (by rintro (h | h) <;> exact Bool.noConfusion h)
  show Q true false ≠ Q false false
  rw [h1, h2]; exact fun h => h ▸ trivial

theorem joint_entailed : Field.Determined joint (fun ω : Acc => Q ω.2 false) True :=
  ⟨⟨(Set.univ, true), rfl⟩, by rintro ω rfl; exact eq_true (Or.inl rfl)⟩

end Examples.Dependent

/-! ## A collective law does not transfer along inclusion -/

namespace Examples.Collective

theorem inclusion_fails :
    let subj : Unit → Set Bool := fun _ => Set.univ
    let T : Set Bool := {false}
    let L : Set Bool → Prop := fun X => true ∈ X
    (∀ ω : Unit, T ⊆ subj ω) ∧ (∀ ω : Unit, L (subj ω)) ∧ ¬ L T := by
  refine ⟨fun _ _ _ => trivial, fun _ => trivial, ?_⟩
  intro h
  exact Bool.noConfusion (Set.mem_singleton_iff.1 h)

end Examples.Collective

end Cascade.Reference.Bearing
