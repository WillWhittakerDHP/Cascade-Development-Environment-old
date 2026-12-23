import CascadeMemory.Inquiry.Issues.ExperimentOrder

/-!
# When `∅ ∈ I` is redundant in the issue order

`∅ ∈ I` is redundant as soon as the situation type `M` is inhabited (then `O₂` is inhabited,
`v` being a function out of `M`).  So the failure in `Issues.ExperimentOrder.empty_mem_needed` occurs only with `M`
empty.
-/

namespace Cascade.Support.Resolution.Limits.ObstructionCatalogue

open Cascade.Observation _root_.Inquiry.Resolution Inquiry.Issues.ExperimentOrder Inquiry.Schema.OutcomeCells

/-- The instance of `Cascade.Inquiry.Issues.ExperimentOrder.down_order_iff_resolves` at an inhabited `M`. -/
example {M O₁ O₂ : Type} [Nonempty M] (Γ : Set M) (u : M → O₁)
    (v : M → O₂) :
    (∀ I : Issue M, (∀ s t, t ⊆ s → s ∈ I → t ∈ I) →
        ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v := by
  haveI : Nonempty O₂ := ⟨v (Classical.arbitrary M)⟩
  exact down_order_iff_resolves Γ u v

end Cascade.Support.Resolution.Limits.ObstructionCatalogue
