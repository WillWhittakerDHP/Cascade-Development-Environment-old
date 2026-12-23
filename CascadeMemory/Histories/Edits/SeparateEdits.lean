import CascadeMemory.Histories.Edits.PremiseRecords
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Withdrawals and corrections commute but cannot be judged separately

Withdrawing an entry reads and writes its standing alone, and correcting it its content alone, so the two commute
(`step_comm`).  A report on the admitted set reads both coordinates.  Two states can therefore report alike after every
word of withdrawals and after every word of corrections, and differ after one of each.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.Examples

open Withdrawal.Ledgers.EntryLedger (Fut le_fut runOps)

/-- Every entry is asserted, nothing rests on anything, and an entry is true exactly when its content is. -/
def standing (c : Fin 3 → Bool) : St Unit (Fin 3) Bool := ⟨fun _ => 1, fun e => some (c e), fun _ c _ => c = true⟩

theorem withdraw_correct_not_joint :
    let S : Setup Unit (Fin 3) := ⟨Set.univ, fun _ => ∅⟩
    let act : St Unit (Fin 3) Bool → Ev Unit (Fin 3) Bool Unit → St Unit (Fin 3) Bool := step S fun _ _ c => c
    let consistent := fun s => (fam S s).Nonempty
    let s := standing ![false, false, true]
    let t := standing ![false, false, false]
    Fut act consistent {.withdraw 0} s t ∧ Fut act consistent {.correct 1 true} s t ∧
      ¬ Fut act consistent ({.withdraw 0} ∪ {.correct 1 true}) s t := by
  intro S act consistent s t
  have bad {e : Fin 3} {s} (h : s.cnt e = 1 ∧ s.content e = some false ∧ ¬ s.law e false ()) : ¬ consistent s :=
    fun ⟨_, hm⟩ => h.2.2 (hm.2 e (.asserted (by simp [env, h.1])) false h.2.1)
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine le_fut (fun s t => (s.cnt 1 = 1 ∧ s.content 1 = some false ∧ ¬ s.law 1 false ()) ∧
      t.cnt 1 = 1 ∧ t.content 1 = some false ∧ ¬ t.law 1 false ())
      (fun s t h => propext (iff_of_false (bad h.1) (bad h.2))) ?_ (by simp [s, t, standing])
    rintro s t _ rfl h
    simpa [act, step] using h
  · refine le_fut (fun s t => (s.cnt 0 = 1 ∧ s.content 0 = some false ∧ ¬ s.law 0 false ()) ∧
      t.cnt 0 = 1 ∧ t.content 0 = some false ∧ ¬ t.law 0 false ())
      (fun s t h => propext (iff_of_false (bad h.1) (bad h.2))) ?_ (by simp [s, t, standing])
    rintro s t _ rfl h
    simpa [act, step, S, Setup.Dep] using h
  · have h := h [.withdraw 0, .correct 1 true] (by simp)
    refine bad (e := 2) ?_ (h.mp ⟨(), trivial, fun e he => ?_⟩)
    · simp [runOps, act, step, t, standing, S, Setup.Dep]
    · cases he with
      | derived hB => exact hB.elim
      | asserted he =>
        revert he
        fin_cases e <;> simp [runOps, act, step, s, standing, S, Setup.Dep, env, Edits.cond]

end Cascade.Histories.Edits.Examples
