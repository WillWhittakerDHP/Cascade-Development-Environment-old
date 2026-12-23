import CascadeMemory.Settling.Remedies.ChangingAccess

/-!
# Tests that come round again

Take a timetable `T : ℕ → Set ι` as the state: the tests `T 0` are accessible now, and a visit leads to the timetable
`fun d => T (d + 1)`.  Suppose something is offered at every visit, so that one can wait by reading a test and ignoring it.
If each test of `U` is offered again within `W` further visits of any date, then what `n` readings of `U` settle is settled
under the timetable in `n * (W + 1)` visits (`settleableOn_of_recurs`).  So a report of such a test saves a bounded
wait: if it lets `n` readings of `U` finish, then `(n + 1) * (W + 1)` visits finish without it.

A test never offered again is different.  What is settled under a timetable is settled with ordinary access to the tests it
ever offers (`settleable_of_settleableOn`), so a report of another test can be worth more than any number of visits.  With
only the first bit ever offered, the report of the second settles parity in one reading
(`Examples.TwoSwitchParity.reportY_suffices`), and without it no number of visits does.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {T : ℕ → Set ι} {U : Set ι} {n : ℕ} {Γ : Set X}

/-- Settling within `n` visits when visit `d` from now offers the tests `T d`. -/
abbrev SettleableOn (R : X → Y → Prop) (t : ι → X → O) (T : ℕ → Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  SettleableFrom R t (fun T : ℕ → Set ι => T 0) (fun T _ _ d => T (d + 1)) T n Γ

theorem settleableOn_of_wait (hT : ∀ d, (T d).Nonempty) (w : ℕ) (h : SettleableOn R t (fun d => T (d + w)) n Γ) :
    SettleableOn R t T (n + w) Γ := by
  induction w generalizing T with
  | zero => exact h
  | succ w ih =>
    obtain ⟨σ, hw, hs⟩ := ih (T := fun d => T (d + 1)) (fun d => hT _) (by simpa only [add_assoc, add_comm 1] using h)
    exact ⟨.ask (hT 0).some fun _ => σ, ⟨(hT 0).some_mem, fun _ => hw⟩, fun _ => settles_mono R t σ (fun _ hx => hx.1) hs⟩

theorem settleableOn_of_recurs {W m : ℕ} (hT : ∀ d, (T d).Nonempty) (hU : ∀ i ∈ U, ∀ d, ∃ w ≤ W, i ∈ T (d + w))
    (hm : n * (W + 1) ≤ m) (h : Settleable R t U n Γ) : SettleableOn R t T m Γ := by
  induction n generalizing T m Γ with
  | zero =>
    obtain ⟨y, hy⟩ := (settleable_zero_iff ..).1 h
    exact ⟨.stop y, trivial, hy⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ | ⟨i, hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact ⟨.stop y, trivial, hy⟩
    obtain ⟨w, hw, hiw⟩ := hU i hi 0
    rw [Nat.succ_mul] at hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show w + 1 ≤ m by omega)
    rw [show m + (w + 1) = m + 1 + w by omega]
    refine settleableOn_of_wait hT w ?_
    have hk := (settlesFrom_ask_iff (R := R) (t := t) (acc := fun T : ℕ → Set ι => T 0) (next := fun T _ _ d => T (d + 1))
      (q := fun d => T (d + w))).2 ⟨hiw, fun o => ih (T := fun d => T (d + 1 + w)) (fun d => hT _)
        (fun i hi d => (hU i hi (d + 1 + w)).imp fun v hv => ⟨hv.1, by convert hv.2 using 2; omega⟩)
        (show n * (W + 1) ≤ m by omega) (h o)⟩
    exact hk.imp' _ fun _ => id

theorem settleable_of_settleableOn (hT : ∀ d, T d ⊆ U) (h : SettleableOn R t T n Γ) : Settleable R t U n Γ := by
  obtain ⟨σ, hw, hs⟩ := h
  refine ⟨σ, ?_, hs⟩
  clear hs
  induction σ generalizing T n with
  | stop y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨hT 0 hw.1, fun o => ih o (fun d => hT _) (hw.2 o)⟩

end Cascade.Settling.Remedies
