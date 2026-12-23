import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Readings that destroy access to other tests

After test `i` is read, the tests in `D i` are no longer accessible.  The case is unchanged, so `settles` applies as it
stands.  With `D i = ∅` for every `i` this is settleability with undisturbed access (`settleableD_empty_iff`).

If `i` is accessible and each cell of `i` is settleable with the access that its reading leaves, one reading more
settles the family (`settleableD_succ_of_cells`), and a strategy that first reads `i` gives such cells
(`cells_of_settles_ask`).  So a strategy that first reads `i` makes the report of `i` sufficient
(`reportSufficesD_of_settles_ask`), and a sufficient report of an accessible test is worth one reading if that reading
destroys nothing accessible (`settleableD_succ_of_report_disjoint`).

Disjointness is needed in the last statement: when each bit's reading destroys access to the other, parity is settleable
at no allowance (`Examples.TwoSwitchParity.not_settleableD`), although the report of either bit is sufficient with one
reading (`Examples.TwoSwitchParity.report_not_worth_reading`).
-/

namespace Cascade.Settling.Remedies

open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- `σ` uses only accessible tests, at most `n` along any branch, where reading `i` removes the
tests `D i` from access for the rest of that branch. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinD (D : ι → Set ι) :
    Set ι → Tree ι O Y → ℕ → Prop
  | _, .done _, _ => True
  | _, .ask _ _, 0 => False
  | A, .ask i k, n + 1 => i ∈ A ∧ ∀ o, (k o).WithinD D (A \ D i) n

def SettleableD (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∃ σ : Tree ι O Y, Tree.WithinD D A σ n ∧ settles R t σ Γ

def ReportSufficesD {β : Type} (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι)
    (n : ℕ) (Γ : Set X) (f : X → β) : Prop :=
  ∀ b, SettleableD R t D A n (fibre f Γ b)

/-! ## No destruction -/

theorem withinD_empty_iff (A : Set ι) :
    ∀ (σ : Tree ι O Y) (n : ℕ), Tree.WithinD (fun _ => ∅) A σ n ↔ σ.Within A n
  | .done _, _ => by simp [Tree.WithinD, Tree.Within]
  | .ask _ _, 0 => by simp [Tree.WithinD, Tree.Within]
  | .ask i k, n + 1 => by
      simp only [Tree.WithinD, Tree.Within, Set.sdiff_empty]
      exact and_congr_right fun _ => forall_congr' fun o => withinD_empty_iff A (k o) n

theorem settleableD_empty_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : SettleableD R t (fun _ => ∅) A n Γ ↔ Settleable R t A n Γ :=
  exists_congr fun σ => and_congr_left fun _ => withinD_empty_iff A σ n

/-! ## Basic facts -/

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.within_of_withinD (D : ι → Set ι) :
    ∀ {A : Set ι} (σ : Tree ι O Y) (n : ℕ), Tree.WithinD D A σ n → σ.Within A n
  | _, .done _, _, _ => trivial
  | _, .ask _ _, 0, h => h
  | _, .ask _ k, n + 1, ⟨hi, hk⟩ =>
      ⟨hi, fun o => within_mono Set.sdiff_subset (k o) le_rfl
        ((k o).within_of_withinD D n (hk o))⟩

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.withinD_mono (D : ι → Set ι) :
    ∀ {A B : Set ι}, A ⊆ B → ∀ (σ : Tree ι O Y) (n : ℕ), Tree.WithinD D A σ n → Tree.WithinD D B σ n
  | _, _, _, .done _, _, _ => trivial
  | _, _, _, .ask _ _, 0, h => h
  | _, _, hAB, .ask _ k, n + 1, ⟨hi, hk⟩ =>
      ⟨hAB hi, fun o => (k o).withinD_mono D (Set.sdiff_subset_sdiff_left hAB) n (hk o)⟩

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.withinD_one_iff (D : ι → Set ι)
    (A : Set ι) (σ : Tree ι O Y) :
    Tree.WithinD D A σ 1 ↔ σ.Within A 1 := by
  cases σ with
  | done _ => simp [Tree.WithinD, Tree.Within]
  | ask i k =>
      simp only [Tree.WithinD, Tree.Within]
      refine and_congr_right fun _ => forall_congr' fun o => ?_
      cases k o <;> simp [Tree.WithinD, Tree.Within]

theorem not_settles_of_inseparable_within (R : X → Y → Prop) (t : ι → X → O) {A : Set ι}
    {a b : X} (hab : ∀ i ∈ A, t i a = t i b) (hR : ∀ y, ¬ (R a y ∧ R b y)) :
    ∀ (σ : Tree ι O Y) (n : ℕ) (Γ : Set X), σ.Within A n → a ∈ Γ → b ∈ Γ → ¬ settles R t σ Γ
  | .done y, _, _, _, ha, hb, hs => hR y ⟨hs a ha, hs b hb⟩
  | .ask _ _, 0, _, hw, _, _, _ => hw
  | .ask i k, n + 1, Γ, ⟨hi, hk⟩, ha, hb, hs =>
      not_settles_of_inseparable_within R t hab hR (k (t i a)) n (cell t Γ i (t i a)) (hk _)
        (show a ∈ cell t Γ i (t i a) from ⟨ha, rfl⟩)
        (show b ∈ cell t Γ i (t i a) from ⟨hb, (hab i hi).symm⟩) (hs _)

/-! ## First readings and reports -/

theorem settleableD_succ_of_cells (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (h : ∀ o, SettleableD R t D (A \ D i) n (cell t Γ i o)) :
    SettleableD R t D A (n + 1) Γ := by
  choose k hk using h
  exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem cells_of_settles_ask (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} {k : O → Tree ι O Y}
    (hw : Tree.WithinD D A (.ask i k) (n + 1)) (hs : settles R t (.ask i k) Γ) :
    i ∈ A ∧ ∀ o, SettleableD R t D (A \ D i) n (cell t Γ i o) :=
  ⟨hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩

theorem reportSufficesD_of_settles_ask (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} {k : O → Tree ι O Y}
    (hw : Tree.WithinD D A (.ask i k) (n + 1)) (hs : settles R t (.ask i k) Γ) :
    ReportSufficesD R t D A n Γ (t i) := fun o =>
  ⟨k o, Tree.withinD_mono D Set.sdiff_subset (k o) n (hw.2 o), hs o⟩

theorem settleableD_succ_of_report_disjoint (R : X → Y → Prop) (t : ι → X → O)
    (D : ι → Set ι) {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (hD : Disjoint (D i) A) (h : ReportSufficesD R t D A n Γ (t i)) :
    SettleableD R t D (A \ D i) (n + 1) Γ ∧ SettleableD R t D A (n + 1) Γ := by
  have hA : A \ D i = A := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxD => Set.disjoint_left.mp hD hxD hx⟩⟩
  have : SettleableD R t D A (n + 1) Γ :=
    settleableD_succ_of_cells R t D hi fun o => by rw [hA]; exact h o
  exact ⟨by rw [hA]; exact this, this⟩

/-! ## Parity under mutual destruction -/

namespace Examples.TwoSwitchParity

open TwoSwitchParity

/-- Reading either bit destroys access to the other. -/
def D (i : Bool) : Set Bool := {!i}

theorem D_readX : D readX = {readY} := rfl
theorem D_readY : D readY = {readX} := rfl

theorem not_settleableD (n : ℕ) :
    ¬ SettleableD R t D Set.univ n (Set.univ : Set Case) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | done p =>
      have h1 := hs (false, false) trivial; have h2 := hs (false, true) trivial
      simp [R] at h1 h2; simp_all
  | ask i k =>
      cases n with
      | zero => exact hw
      | succ m =>
          obtain ⟨-, hk⟩ := hw
          have hw' : Tree.Within (Set.univ \ D i) (k false) m :=
            Tree.within_of_withinD D (k false) m (hk false)
          cases i with
          | false =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (false, true)) ?_ ?_ (k false) m (cell t Set.univ false false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = «false» := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all
          | true =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (true, false)) ?_ ?_ (k false) m (cell t Set.univ true false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = «true» := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all

theorem reportX_sufficesD : ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) :=
  fun b => by
    obtain ⟨σ, hw, hs⟩ := reportX_suffices Set.univ trivial b
    exact ⟨σ, (Tree.withinD_one_iff D _ σ).mpr hw, hs⟩

theorem reportY_sufficesD : ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readY) :=
  fun b => by
    obtain ⟨σ, hw, hs⟩ := reportY_suffices Set.univ trivial b
    exact ⟨σ, (Tree.withinD_one_iff D _ σ).mpr hw, hs⟩

theorem report_not_worth_reading :
    readX ∈ (Set.univ : Set Bool) ∧
      ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) ∧
      ¬ SettleableD R t D Set.univ (1 + 1) (Set.univ : Set Case) :=
  ⟨trivial, reportX_sufficesD, not_settleableD 2⟩

theorem not_forall_report_worth_reading :
    ¬ ∀ (Γ : Set Case) (i : Bool) (A : Set Bool) (n : ℕ), i ∈ A →
      ReportSufficesD R t D A n Γ (t i) → SettleableD R t D A (n + 1) Γ :=
  fun h => not_settleableD 2 (h Set.univ readX Set.univ 1 trivial reportX_sufficesD)

theorem D_not_disjoint (i : Bool) : ¬ Disjoint (D i) Set.univ := by
  simp [D]

end Examples.TwoSwitchParity

end Cascade.Settling.Remedies
