import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Maximal coherent sets of records

Records `R` with a satisfaction relation to worlds `W`, and a family `Γ` of worlds.

* The profile of a world of the family, the set of records it satisfies, is jointly coherent (`profile_coherent`), and
  two worlds have one profile exactly when no record tells them apart (`profile_eq_iff_agree`).
* Every maximal jointly coherent set is the profile of a world of the family (`maximal_is_profile`); when each record
  has a contrary, every profile is maximal (`profile_maximal_of_negations`).
* Two families can have the same records and the same pairwise incidences and differ in joint coherence
  (`Examples.UnrealizedTriangle.pairwise_same_joint_differs`), and a maximal pairwise coherent set need not be a profile
  (`Examples.UnrealizedTriangle.unrealized_candidate`).
* Profiles are injective on the family iff the records separate its worlds (`profile_injective_iff_separates`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

variable {W R : Type}

/-- The records a world satisfies. -/
def profile (sem : R → W → Prop) (w : W) : Set R := {r | sem r w}

/-- A set of records is **jointly coherent** on a family when one world of the family satisfies them all. -/
def JointCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∃ w ∈ Γ, ∀ r ∈ S, sem r w

/-- Two records are **distinguished** on a family when no world of it satisfies both. -/
def Dist (sem : R → W → Prop) (Γ : Set W) (r r' : R) : Prop := ¬ ∃ w ∈ Γ, sem r w ∧ sem r' w

/-- A set of records is **pairwise coherent** when no two of its records are distinguished. -/
def PairCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∀ r ∈ S, ∀ r' ∈ S, ¬ Dist sem Γ r r'

/-- A **derived candidate state**: a maximal coherent set of records (for either notion of coherence). -/
def Maximal (Coh : Set R → Prop) (S : Set R) : Prop := Coh S ∧ ∀ T, Coh T → S ⊆ T → T = S

theorem profile_coherent (sem : R → W → Prop) {Γ : Set W} {w : W} (hw : w ∈ Γ) :
    JointCoh sem Γ (profile sem w) := ⟨w, hw, fun _ hr => hr⟩

theorem pairCoh_of_jointCoh {sem : R → W → Prop} {Γ : Set W} {S : Set R} (h : JointCoh sem Γ S) :
    PairCoh sem Γ S := by
  obtain ⟨w, hw, hall⟩ := h
  exact fun r hr r' hr' hd => hd ⟨w, hw, hall r hr, hall r' hr'⟩

theorem profile_eq_iff_agree (sem : R → W → Prop) (w w' : W) :
    profile sem w = profile sem w' ↔ ∀ r, sem r w ↔ sem r w' := by
  constructor
  · intro h r
    exact ⟨fun hr => (h ▸ (show r ∈ profile sem w from hr) : r ∈ profile sem w'),
      fun hr => (h.symm ▸ (show r ∈ profile sem w' from hr) : r ∈ profile sem w)⟩
  · intro h
    ext r
    exact h r

theorem profile_maximal_of_negations (sem : R → W → Prop) {Γ : Set W} (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {w : W} (hw : w ∈ Γ) :
    Accounts.Maximal (JointCoh sem Γ) (profile sem w) := by
  refine ⟨profile_coherent sem hw, fun T hT hsub => ?_⟩
  obtain ⟨w', -, hall⟩ := hT
  refine Set.Subset.antisymm (fun r hr => ?_) hsub
  by_contra hnot
  have h1 : sem (neg r) w := (hneg r w).2 hnot
  have h2 : sem (neg r) w' := hall _ (hsub h1)
  exact (hneg r w').1 h2 (hall r hr)

theorem maximal_is_profile (sem : R → W → Prop) {Γ : Set W} {S : Set R} (hS : Accounts.Maximal (JointCoh sem Γ) S) :
    ∃ w ∈ Γ, S = profile sem w := by
  obtain ⟨⟨w, hw, hall⟩, hmax⟩ := hS
  exact ⟨w, hw, (hmax _ (profile_coherent sem hw) fun r hr => hall r hr).symm⟩

theorem profile_injective_iff_separates (sem : R → W → Prop) (Γ : Set W) :
    (∀ w ∈ Γ, ∀ w' ∈ Γ, profile sem w = profile sem w' → w = w') ↔
      ∀ w ∈ Γ, ∀ w' ∈ Γ, w ≠ w' → ∃ r, ¬ (sem r w ↔ sem r w') := by
  constructor
  · intro h w hw w' hw' hne
    by_contra hno
    refine hne (h w hw w' hw' ((profile_eq_iff_agree sem w w').2 fun r => ?_))
    by_contra hr
    exact hno ⟨r, hr⟩
  · intro h w hw w' hw' hp
    by_contra hne
    obtain ⟨r, hr⟩ := h w hw w' hw' hne
    exact hr ((profile_eq_iff_agree sem w w').1 hp r)

/-! ### Pairwise and joint coherence -/

namespace Examples.UnrealizedTriangle

/-- Three records. -/
abbrev Rc := Fin 3

/-- Three worlds; world `i` satisfies every record except record `i`. -/
def sem3 : Rc → Fin 3 → Prop := fun r w => r ≠ w

/-- Four worlds: the same three, and one satisfying all three records. -/
def sem4 : Rc → Fin 4 → Prop := fun r w => (r : ℕ) ≠ (w : ℕ)

theorem pairwise_same_joint_differs :
    (∀ r r' : Rc, ¬ Dist sem3 Set.univ r r') ∧ (∀ r r' : Rc, ¬ Dist sem4 Set.univ r r') ∧
      ¬ JointCoh sem3 Set.univ Set.univ ∧ JointCoh sem4 Set.univ Set.univ := by
  refine ⟨fun r r' hd => hd ?_, fun r r' hd => hd ⟨3, trivial, ?_, ?_⟩, ?_, ⟨3, trivial, fun r _ => ?_⟩⟩
  · have key : ∀ r r' : Fin 3, ∃ w : Fin 3, r ≠ w ∧ r' ≠ w := by decide
    obtain ⟨w, h1, h2⟩ := key r r'
    exact ⟨w, trivial, h1, h2⟩
  · show (r : ℕ) ≠ 3; omega
  · show (r' : ℕ) ≠ 3; omega
  · rintro ⟨w, -, hall⟩
    exact hall w trivial rfl
  · show (r : ℕ) ≠ 3; omega

theorem unrealized_candidate :
    Accounts.Maximal (PairCoh sem3 Set.univ) Set.univ ∧ ∀ w : Fin 3, profile sem3 w ≠ Set.univ := by
  refine ⟨⟨fun r _ r' _ => pairwise_same_joint_differs.1 r r', fun T _ hsub => Set.Subset.antisymm
    (fun _ _ => trivial) hsub⟩, fun w h => ?_⟩
  have : w ∈ profile sem3 w := h ▸ trivial
  exact this rfl

end Examples.UnrealizedTriangle

end Cascade.State.Present.Accounts
