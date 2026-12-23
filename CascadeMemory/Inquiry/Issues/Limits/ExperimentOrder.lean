import CascadeMemory.Inquiry.Issues.ExperimentOrder

/-!
# B006 critic-1 probe of `B006.ExperimentOrder` (e5f31e4)

`∅ ∈ I` is redundant as soon as the situation type `M` is inhabited (then `O₂` is inhabited,
`v` being a function out of `M`). So `empty_mem_needed` lives only at `M = Empty`.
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
