import CascadeMemory.Reports.FaultLedger.OrderEffects

/-!
# The charged sources are the coarsest exact state

If every source has a positive cost, two files have the same per-source costs after every continuation exactly when they
charge the same sources at every history, that is, when their ledgers agree (`OrderEffects.ledger_eq_iff_violSrc_eq`).
The continuations are arbitrary: any source may report again, with any content.
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger

variable {H σ : Type*} [DecidableEq σ]

theorem future_pcost_eq_iff (b : H → ℕ) {cost : σ → ℕ} (hc : ∀ s, 0 < cost s) (xs xs' : List (LReport H σ)) :
    (∀ ys, pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys)) ↔ violSrc xs = violSrc xs' := by
  refine ⟨fun e => ?_, fun e ys => pcost_eq_of_ledger_eq b cost
    (future_of_ledger_eq.{_, _, 0} b cost ((OrderEffects.ledger_eq_iff_violSrc_eq b cost xs xs').2 e) ys).1⟩
  funext h
  ext s
  have e₀ := congrFun (e []) h
  have e₁ := congrFun (e [⟨s, fun _ => true⟩]) h
  have key (zs : List (LReport H σ)) : violSrc (zs ++ [⟨s, fun _ => true⟩]) h = insert s (violSrc zs h) := by
    ext; simp [violSrc]
  simp only [pcost, key, List.append_nil, Nat.add_left_cancel_iff] at e₀ e₁
  have := hc s
  by_cases h₁ : s ∈ violSrc xs h <;> by_cases h₂ : s ∈ violSrc xs' h <;>
    simp only [h₁, h₂, Finset.insert_eq_of_mem, Finset.sum_insert, not_false_eq_true] at e₁ ⊢ <;> omega

end Cascade.Reports.FaultLedger
