import CascadeMemory.Answer.Field.Realization

/-!
# Withdrawing the last supplier is not a restriction

Outcomes of a diagnostic question, with `uninterpreted` as a value. If withdrawing the last
supplier `A` turned the field `{no}` into `{uninterpreted}`, no carrier, readout and premises
present the two fields by restriction (`Support.fam`): restriction can only add outcomes on
withdrawal (`Support.field_anti`).
-/

namespace Cascade.Answer.Field.Realization.Withdrawal
open Cascade

inductive Outcome | yes | no | uninterpreted deriving DecidableEq

theorem withdrawal_not_restriction {M P : Type} (base : Set M) (prem : P → M → Prop)
    (q : M → Withdrawal.Outcome) (a : P)
    (hwith : Answer.Field (Support.fam base prem {a}) q = {Outcome.no})
    (hwithout : Answer.Field (Support.fam base prem ∅) q = {Outcome.uninterpreted}) : False := by
  have h := Support.field_anti (base := base) (prem := prem) (q := q)
    (Set.empty_subset ({a} : Set P))
  rw [hwith, hwithout] at h
  have := h (Set.mem_singleton Outcome.no)
  simp at this

/-- The outcome `uninterpreted` joins `no` when the one supplier is withdrawn: the field is `{no}` with it and
`{no, uninterpreted}` without. -/
def lastSupplierField (S : Set Unit) : Set Withdrawal.Outcome :=
  {o | o = Outcome.no ∨ (() ∉ S ∧ o = Outcome.uninterpreted)}

theorem lastSupplierField_anti :
    ∀ ⦃S T : Set Unit⦄, S ⊆ T → lastSupplierField T ⊆ lastSupplierField S := by
  rintro S T h o (ho | ⟨hT, ho⟩)
  · exact Or.inl ho
  · exact Or.inr ⟨fun hS => hT (h hS), ho⟩

end Cascade.Answer.Field.Realization.Withdrawal
