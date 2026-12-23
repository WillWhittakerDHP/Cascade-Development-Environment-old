import CascadeMemory.Inquiry.RestrictionFutures.Compression
import CascadeMemory.Observation.Filtering.SetMembership
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Futures of a family under relational operations

Each operation `o` is a relation `R o` between cases and takes a family to its successors.  Restriction by evidence `E`
is the relation `m' = m ∧ m ∈ E`; an operation that some cases cannot undergo has no successor there; and a change of
carrier along a graph of carriers `W c` is a relation on `Σ c, W c`.  When `q` has a possible value, two families
have the same resolution of `q` after every word of operations from `Ω` exactly when their pairs of members clash after
the same words (`fut_partIssue_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.RelationalOperations

open _root_.Inquiry.Resolution
open _root_.Organization.Incidence (exImg)
open Withdrawal.Ledgers.EntryLedger (runOps Fut)

variable {W Op B : Type}

/-- The family after one operation. -/
def step (R : Op → W → W → Prop) (Γ : Set W) (o : Op) : Set W := exImg (R o) Γ

/-- The words from `Ω` after which some successor of `x` and some successor of `y` give `q` different values. -/
def clashes (R : Op → W → W → Prop) (Ω : Set Op) (q : W → B) (x y : W) : Set (List Op) :=
  {w | (∀ o ∈ w, o ∈ Ω) ∧ ∃ x' ∈ runOps (step R) {x} w, ∃ y' ∈ runOps (step R) {y} w, q x' ≠ q y'}

theorem mem_runOps_step (R : Op → W → W → Prop) (w : List Op) (Γ : Set W) (m : W) :
    m ∈ runOps (step R) Γ w ↔ ∃ x ∈ Γ, m ∈ runOps (step R) {x} w := by
  induction w generalizing Γ with
  | nil => simp [runOps]
  | cons o w ih =>
    show m ∈ runOps (step R) (step R Γ o) w ↔ ∃ x ∈ Γ, m ∈ runOps (step R) (step R {x} o) w
    rw [ih]
    simp only [ih (step R {_} o)]
    simp only [step, exImg, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    tauto

theorem fut_partIssue_iff [Nonempty B] {R : Op → W → W → Prop} {Ω : Set Op} {q : W → B} {Γ Γ' : Set W} :
    Fut (step R) (· ∈ partIssue q) Ω Γ Γ' ↔
      ⋃ x ∈ Γ, ⋃ y ∈ Γ, clashes R Ω q x y = ⋃ x ∈ Γ', ⋃ y ∈ Γ', clashes R Ω q x y := by
  have key : ∀ Γ w, w ∈ ⋃ x ∈ Γ, ⋃ y ∈ Γ, clashes R Ω q x y ↔
      (∀ o ∈ w, o ∈ Ω) ∧ runOps (step R) Γ w ∉ partIssue q := by
    intro Γ w
    rw [Compression.notMem_partIssue_iff_pair]
    simp only [Set.mem_iUnion, clashes, Set.mem_ofPred_eq, exists_prop, mem_runOps_step R w Γ]
    grind
  simp only [Set.ext_iff, key, Fut, eq_iff_iff, and_congr_right_iff, not_iff_not]

end Cascade.Inquiry.RestrictionFutures.RelationalOperations
