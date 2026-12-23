import CascadeMemory.Reports.FaultLedger.OrderEffects

/-!
# The charged sources are the coarsest exact state

If every source has a positive cost, two files have the same per-source costs after every continuation exactly when they
charge the same sources at every history, that is, when their ledgers agree (`OrderEffects.ledger_eq_iff_violSrc_eq`).
The continuations are arbitrary: any source may report again, with any content (`future_pcost_eq_iff`).

If a continuation charges at least the sources `K h` at each history `h`, two files that charge the same sources outside
`K h` at every `h` have the same costs after it, whatever the costs of the sources: the sources charged anyway can be
left out of the state (`pcost_append_eq_of_charged`).  If the costs are positive and some file charges exactly the
sources `K h`, no others can be left out: files that agree after all such continuations charge the same sources outside
`K h` (`future_pcost_eq_iff_of_charged`).  Positive costs are needed only for this converse.
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger

variable {H σ : Type*} [DecidableEq σ]

theorem pcost_append_eq_of_charged (b : H → ℕ) (cost : σ → ℕ) {K : H → Finset σ} {xs xs' ys : List (LReport H σ)}
    (hy : ∀ h, K h ⊆ violSrc ys h) (e : ∀ h, violSrc xs h \ K h = violSrc xs' h \ K h) :
    pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys) := by
  funext h
  have (us : List (LReport H σ)) : violSrc (us ++ ys) h = violSrc us h \ K h ∪ violSrc ys h := by
    ext s
    have := @hy h s
    simp only [violSrc_append, Finset.mem_union, Finset.mem_sdiff] at *
    tauto
  simp only [pcost, this, e h]

theorem future_pcost_eq_iff_of_charged (b : H → ℕ) {cost : σ → ℕ} (hc : ∀ s, 0 < cost s) {K : H → Finset σ}
    (hK : ∃ zs : List (LReport H σ), violSrc zs = K) (xs xs' : List (LReport H σ)) :
    (∀ ys, (∀ h, K h ⊆ violSrc ys h) → pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys)) ↔
      ∀ h, violSrc xs h \ K h = violSrc xs' h \ K h := by
  obtain ⟨zs, rfl⟩ := hK
  refine ⟨fun e h => ?_, fun e ys hy => pcost_append_eq_of_charged b cost hy e⟩
  ext s
  have e₀ := congrFun (e zs fun _ => subset_rfl) h
  have e₁ := congrFun (e (zs ++ [⟨s, fun _ => true⟩]) fun _ => by
    rw [violSrc_append]; exact Finset.subset_union_left) h
  have key : violSrc [(⟨s, fun _ => true⟩ : LReport H σ)] h = {s} := by simp [violSrc]
  simp only [← List.append_assoc, pcost, violSrc_append, key, Nat.add_left_cancel_iff, Finset.union_singleton] at e₀ e₁
  have := hc s
  by_cases h₀ : s ∈ violSrc zs h <;> by_cases h₁ : s ∈ violSrc xs h <;> by_cases h₂ : s ∈ violSrc xs' h <;>
    simp_all [Finset.sum_insert]

theorem future_pcost_eq_iff (b : H → ℕ) {cost : σ → ℕ} (hc : ∀ s, 0 < cost s) (xs xs' : List (LReport H σ)) :
    (∀ ys, pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys)) ↔ violSrc xs = violSrc xs' := by
  simpa [funext_iff] using future_pcost_eq_iff_of_charged b hc (K := fun _ => ∅) ⟨[], rfl⟩ xs xs'

end Cascade.Reports.FaultLedger
