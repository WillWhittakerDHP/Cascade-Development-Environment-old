import CascadeMemory.Dynamics.FutureEquivalence.Exchange

/-!
# Functions of a log that do not depend on the order of the reports

Take as state the whole log of reports and let a report be appended.  Then an answer `F` computed from the log in any
way is the same for all orders of the reports exactly if any two reports exchange, up to future equivalence, at every
log (`perm_invariant_iff_exchangeOn`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.Exchange

variable {X α : Type*}

theorem perm_invariant_iff_exchangeOn (F : List X → α) :
    (∀ s t : List X, s.Perm t → F s = F t) ↔ ExchangeOn (fun s x => s ++ [x]) F Set.univ Set.univ := by
  constructor
  · intro h s _ x _ y _ w _
    simp only [runOps_append_log, List.append_assoc]
    exact h _ _ (.append_left s (.append_right w (.swap y x [])))
  · intro h s t hp
    simpa [runOps_append_log] using
      perm_futEq_of_exchangeOn (fun _ _ _ => trivial) h hp (fun _ _ => trivial) [] trivial [] (by simp)

end Cascade.Dynamics.FutureEquivalence.Exchange
