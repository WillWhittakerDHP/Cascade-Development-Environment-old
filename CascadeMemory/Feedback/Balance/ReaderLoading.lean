import Mathlib
import CascadeMemory.Assembly.Ports.AffineWriterReader
import CascadeMemory.Feedback.Balance.Scalar

/-!
# The feedback balance is a junction with zero total flow

A writer at drive `u` whose value falls by `h` per unit of flow, `v = u - h i`, is read by a reader that draws the
flow `j` with `p j = t v`.  Joined with `i = j`, their states are the balances of the loop `p s = t (u - h s)`
(`conserving_iff_balance`), so for a linear reader the conserving assembly of `Assembly.Ports` is a linear loop
(`mem_Cons_iff_balance`).  Read at the shared value, the balance says that the flows drawn there by the two members sum
to zero (`U_eq_iff_total_flow_zero`).  All three allow nonlinear `p` and `t`, except the comparison with `Cons`.
-/

set_option autoImplicit false

namespace Cascade.Feedback.Balance

open Assembly.Ports.AffineWriterReader Scalar.Fibre

theorem conserving_iff_balance {p t : ℝ → ℝ} {h u : ℝ} (m : St ℝ) :
    wport m ∈ W u h ∧ p m.2.2 = t m.1 ∧ m.2.1 = m.2.2 ↔ ∃ s, p s = t (u - h * s) ∧ m = (u - h * s, s, s) := by
  obtain ⟨v, i, j⟩ := m
  constructor
  · rintro ⟨rfl : v = u - h * i, e, rfl : i = j⟩
    exact ⟨i, e, rfl⟩
  · rintro ⟨s, e, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : v = u - h * s ∧ i = s ∧ j = s := by simpa using he
    exact ⟨rfl, e, rfl⟩

theorem mem_Cons_iff_balance {g h u : ℝ} (m : St ℝ) :
    m ∈ Cons u h g ↔ ∃ s, s = g * (u - h * s) ∧ m = (u - h * s, s, s) :=
  conserving_iff_balance (p := id) (t := (g * ·)) m

theorem U_eq_iff_total_flow_zero (p : ℝ ≃ ℝ) (t : ℝ → ℝ) {h u e : ℝ} (hh : h ≠ 0) :
    U p t h e = u ↔ (e - u) / h + p.symm (t e) = 0 := by
  rw [U, k, div_add' _ _ _ hh, div_eq_zero_iff, or_iff_left hh]
  constructor <;> intro H <;> linarith

end Cascade.Feedback.Balance
