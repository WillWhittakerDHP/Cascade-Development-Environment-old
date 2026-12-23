import CascadeMemory.Inquiry.Revision.Bitemporal

/-!
# What a bitemporal log identifies

A row of the log names a valid time, not the row it corrects.  Two corrections admitted at the same stage may be
exchanged without changing the family exactly when they concern different valid times or give the same value; otherwise
their order in the log, which their stages do not supply, decides (`fam_swap_iff`).  Rows about other valid times,
and rows admitted after `k`, leave the value in force as of `k` (`current_append_of_ne`).  So the valid time of
an earlier row cannot itself be corrected by appending rows: that needs an identity for the row.

In the event histories a correction does name its entry (`Histories.Edits.Ev.correct`), but an entry there has no valid
time of its own; and the valid times here are points, not intervals.  Which interval of validity stays attached to an
identified entry when it is corrected is therefore not modelled in either.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

theorem current_append_of_ne (k : ℕ) (log more : List Entry) (v : Fin 2) (h : ∀ e ∈ more, e.stage ≤ k → e.vt ≠ v) :
    current k (log ++ more) v = current k log v := by
  have : held k more v = [] := List.filter_eq_nil_iff.2 fun e he => by simpa using h e he
  unfold current held at *
  rw [List.filter_append, this, List.append_nil]

theorem current_append_self (k : ℕ) (log : List Entry) (e : Entry) (he : e.stage ≤ k) :
    current k (log ++ [e]) e.vt = some e.val := by
  simp [current, held, he]

theorem fam_swap_iff (k : ℕ) (log : List Entry) (x y : Entry) (hx : x.stage ≤ k) (hy : y.stage ≤ k) :
    fam k (log ++ [x, y]) = fam k (log ++ [y, x]) ↔ (x.vt = y.vt → x.val = y.val) := by
  have e (a b : Entry) : log ++ [a, b] = (log ++ [a]) ++ [b] := by simp
  constructor
  · intro h hv
    have h1 := field_of_current (e x y ▸ current_append_self k (log ++ [x]) y hy)
    have h2 := field_of_current (e y x ▸ current_append_self k (log ++ [y]) x hx)
    rw [h, ← hv, h2] at h1
    simpa using h1
  · intro h
    have : current k (log ++ [x, y]) = current k (log ++ [y, x]) := by
      funext v
      by_cases h1 : x.vt = v <;> by_cases h2 : y.vt = v <;> simp_all [current, held]
    simp only [fam, this]

end Cascade.Inquiry.Revision.Bitemporal
