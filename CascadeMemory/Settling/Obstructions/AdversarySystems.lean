import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Adversary systems

An *adversary system* is a graded family `F k` of sets of situations: every member is unwarranted (no common acceptable
response), and for every member of `F (k+1)` and every accessible test, some outcome cell is a member of `F k`.  The
cell kept may depend on the test asked.

* `not_settleable_of_adversary`: an adversary system with `Γ ∈ F n` refutes settling within `n`.
* `adversary_unsettleable`: conversely the sets not settleable within `k` form one.
* `not_settleable_iff_adversary`: `Γ` is not settleable within `n` iff some adversary system has `Γ ∈ F n`.
* `all_reports_fail_iff`: the same for each report of a menu.
-/

namespace Cascade.Settling.Remedies

open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- An adversary system with access `A`; it is one for `Γ` within `n` readings when `Γ ∈ F n`. -/
def Adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (F : ℕ → Set (Set X)) : Prop :=
  (∀ k, ∀ S ∈ F k, ¬ ∃ y, ∀ x ∈ S, R x y) ∧
  (∀ k, ∀ S ∈ F (k + 1), ∀ i ∈ A, ∃ o, cell t S i o ∈ F k)

theorem not_settles_of_adversary {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {F : ℕ → Set (Set X)} (hF : Adversary R t A F) :
    ∀ (σ : Tree ι O Y) (k : ℕ) (S : Set X), σ.Within A k → S ∈ F k → ¬ settles R t σ S
  | .done y, k, S, _, hS, hs => hF.1 k S hS ⟨y, hs⟩
  | .ask i c, 0, _, hw, _, _ => hw
  | .ask i c, k + 1, S, hw, hS, hs => by
      obtain ⟨o, ho⟩ := hF.2 k S hS i hw.1
      exact not_settles_of_adversary hF (c o) k _ (hw.2 o) ho (hs o)

theorem not_settleable_of_adversary {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {F : ℕ → Set (Set X)} (hF : Adversary R t A F) (hΓ : Γ ∈ F n) :
    ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩; exact not_settles_of_adversary hF σ n Γ hw hΓ hs

theorem adversary_unsettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    Adversary R t A (fun k => {S | ¬ Settleable R t A k S}) := by
  refine ⟨fun k S hS hw => ?_, fun k S hS i hi => ?_⟩
  · cases k with
    | zero => exact hS ((Settling.settleable_zero_iff R t A S).2 hw)
    | succ k => exact hS ((Settling.settleable_succ_iff R t A k S).2 (Or.inl hw))
  · by_contra h
    push_neg at h
    exact hS ((Settling.settleable_succ_iff R t A k S).2 (Or.inr ⟨i, hi, fun o => not_not.1 (h o)⟩))

theorem not_settleable_iff_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) :
    ¬ Settleable R t A n Γ ↔ ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ Γ ∈ F n :=
  ⟨fun h => ⟨_, adversary_unsettleable R t A, h⟩,
   fun ⟨_, hF, hΓ⟩ => not_settleable_of_adversary hF hΓ⟩

/-! ## A menu of reports

Every report `f j` fails within `n` iff for each `j` some fibre carries an adversary system.  The fibre and the system
may depend on `j`. -/

theorem all_reports_fail_iff {J : Type} {β : J → Type} (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (n : ℕ) (Γ : Set X) (f : (j : J) → X → β j) :
    (∀ j, ¬ ReportSuffices R t A n Γ (f j)) ↔
      ∀ j, ∃ b, ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ fibre (f j) Γ b ∈ F n := by
  refine forall_congr' fun j => ?_
  unfold ReportSuffices
  push_neg
  exact exists_congr fun b => not_settleable_iff_adversary R t A n _

end Cascade.Settling.Remedies
