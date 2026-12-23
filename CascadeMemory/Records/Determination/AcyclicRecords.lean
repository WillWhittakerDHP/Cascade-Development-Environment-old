import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# When records that agree on their overlaps come from one law

`exists_law_iff` decides whether given records are compatible by linear inequalities.  Vorob'ev's question is for
which systems of recorded sets agreement on the overlaps is already enough.  The expected answer is running
intersection in some order, which `Histories.JointReturns.PossibleRecords.exists_order_iff_cliques` restates
without an order.
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Form.Glue.Windows.JoinDependency (RunningIntersection)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of a table on `R` that concerns `R ∩ R'`: the weight of the entries agreeing with `ω` there. -/
def overlapMarginal {R : Finset ι} (R' : Finset ι) (m : (R → Bool) → ℚ) (ω : ι → Bool) : ℚ :=
  ∑ v : R → Bool, if ∀ i : R, (i : ι) ∈ R' → v i = ω i then m v else 0

/-- Nonnegative tables on the recorded sets that agree on every overlap. -/
def CompatibleTables (R : κ → Finset ι) (m : ∀ j, (R j → Bool) → ℚ) : Prop :=
  (∀ j v, 0 ≤ m j v) ∧ ∀ j k ω, overlapMarginal (R k) (m j) ω = overlapMarginal (R j) (m k) ω

/-- Vorob'ev's theorem for binary parts: every family of tables that agree on their overlaps is the family of
records of one nonnegative law iff the recorded sets can be ordered with running intersection. -/
def compatible_records_extend_iff : Cascade.Wanted :=
  ⟨∀ (a b : ℕ) (R : Fin b → Finset (Fin a)),
    (∀ m : ∀ j, (R j → Bool) → ℚ, CompatibleTables R m →
      ∃ μ : (Fin a → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) ∧ ∀ j, record μ (R j) = m j) ↔
      ∃ σ : Fin b ≃ Fin b, RunningIntersection fun k => (R (σ k) : Set (Fin a))⟩

end Cascade.Records.Determination
