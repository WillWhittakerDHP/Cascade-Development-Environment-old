import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# When records that agree on their overlaps come from one law

Tables on sets of binary parts, and their agreement on every overlap (`CompatibleTables`).
`compatible_records_extend_iff` states Vorob'ev's theorem for binary parts, as a `Wanted` not proved here: agreement on
the overlaps is enough for a common nonnegative law exactly when the recorded sets have the running intersection
property in some order.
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

def compatible_records_extend_iff : Cascade.Wanted :=
  ⟨∀ (a b : ℕ) (R : Fin b → Finset (Fin a)),
    (∀ m : ∀ j, (R j → Bool) → ℚ, CompatibleTables R m →
      ∃ μ : (Fin a → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) ∧ ∀ j, record μ (R j) = m j) ↔
      ∃ σ : Fin b ≃ Fin b, RunningIntersection fun k => (R (σ k) : Set (Fin a))⟩

end Cascade.Records.Determination
