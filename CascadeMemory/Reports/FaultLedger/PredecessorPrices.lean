import Mathlib

/-!
# Prices that depend on the set of earlier reports

A report `a` read after the set `S` of reports is charged `m S a`.  The total is the same for all orders of reading,
whatever was read before, exactly when `m S a + m (insert a S) b = m S b + m (insert b S) a` for all `S`, `a`, `b`
(`total_perm_iff`).  That the price depends only on the set of earlier reports is not enough: see
`Cascade.Reports.FaultLedger.OrderEffects.primInc_set` and `primacy_order_effect_W`.

If the reports may first be labelled, the labels need a reason of their own.  Labelled with its position, a list is
determined by its set of labelled reports, so every rule depends only on that set (`exists_rule_of_positions`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.PredecessorPrices

variable {R M β : Type*}

/-- The total charge for reading a list after the reports in `S`, when `a` read after `S` is charged `m S a`. -/
def total [DecidableEq R] [AddCommMonoid M] (m : Finset R → R → M) : Finset R → List R → M
  | _, [] => 0
  | S, a :: l => m S a + total m (insert a S) l

theorem total_perm_iff [DecidableEq R] [AddCommMonoid M] (m : Finset R → R → M) :
    (∀ S l l', l.Perm l' → total m S l = total m S l') ↔
      ∀ S a b, m S a + m (insert a S) b = m S b + m (insert b S) a := by
  refine ⟨fun h S a b => by simpa [total] using h S _ _ (.swap b a []), fun h S l l' hl => ?_⟩
  induction hl generalizing S with
  | nil => rfl
  | cons a _ ih => simp only [total, ih]
  | swap a b l => simp only [total, ← add_assoc, h S b a, Finset.insert_comm a b]
  | trans _ _ h₁ h₂ => exact (h₁ S).trans (h₂ S)

theorem exists_rule_of_positions (f : List R → β) :
    ∃ g : Set (ℕ × R) → β, ∀ xs, f xs = g {p | xs[p.1]? = some p.2} := by
  have inj : Function.Injective fun xs : List R => {p : ℕ × R | xs[p.1]? = some p.2} := fun xs ys h =>
    List.ext_getElem? fun i => Option.ext fun a => Set.ext_iff.1 h (i, a)
  exact ⟨Function.extend _ f fun _ => f [], fun xs => (inj.extend_apply f _ xs).symm⟩

end Cascade.Reports.FaultLedger.PredecessorPrices
