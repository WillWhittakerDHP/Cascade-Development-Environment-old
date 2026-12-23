import CascadeMemory.Withdrawal.Partners.Equivalence
import Mathlib.Order.Minimal

/-!
# Minimal withdrawals do not describe admission that a withdrawal can end

When withdrawing can only enlarge what is admitted, the withdrawals under which an entry is admitted form an upper set,
and over finitely many reports the minimal ones determine it.  When withdrawing can also remove entries this fails: two entries
of the antitone side `W1` have the same minimal admitting withdrawal, the empty one, and part once the report is
withdrawn.  Admission of the first is not monotone, so no positive Boolean function of the withdrawn reports gives it.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

theorem minimal_withdrawals_not_determine :
    {D | Minimal (fun D => W1 D () false) D} = {D | Minimal (fun D => W1 D () true) D} ∧
      ¬ Monotone (fun D => W1 D () false) ∧ ¬ W1 {()} () false ∧ W1 {()} () true := by
  have h : ¬ W1 {()} () false := by simp [W1]
  refine ⟨?_, fun hm => h (hm (Set.empty_subset _) (.inr rfl)), h, .inl rfl⟩
  have min (b : Bool) (D : Set Unit) : Minimal (fun D => W1 D () b) D ↔ D = ∅ :=
    ⟨fun hD => Set.subset_empty_iff.1 (hD.2 (.inr rfl) (Set.empty_subset D)),
      fun e => e ▸ ⟨.inr rfl, fun _ _ _ => Set.empty_subset _⟩⟩
  simp only [min]

end Cascade.Withdrawal.Partners
