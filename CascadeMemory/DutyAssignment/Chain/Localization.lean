import Mathlib.Tactic.Common
import Mathlib.Order.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Localizing a failure along a chain

A chain of stages `P 0, P 1, …, P n` (propositions about one history); link `i` (for `i < n`) is `P i → P (i+1)`. Some
links are *assigned* (a component carries the duty that the link hold).

* `thermostat`, `compose3`: the four-stage instance (demand, signal, relay, heat) directly; `thermoChain` is the same
  instance as a chain of links.
* `chain_holds`: all links holding carries `P 0` to `P n`.
* `exists_failing_link`: `P 0 ∧ ¬ P n` gives a failing link.
* `localize`: if moreover every assigned link holds, some unassigned link fails.
* `all_assigned_breach`: if every link is assigned, a failure is a breach of some assigned duty.
* `subdivide_sound`: two sub-duties through an intermediate stage imply the composite duty.
* `Subdivision.*`: the link `True → False` breaches its duty when assigned undivided (`coarse_breach`); split at an
  intermediate stage with only the second sub-link assigned, the composite fails and no assigned duty is breached
  (`fine_fails`, `fine_no_breach`), the failure being at the unassigned first sub-link (`fine_unassigned_fails`).
* `localize_hist`: the same localization for predicates on histories, pointwise.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Chain

theorem thermostat {D S R Hh : Prop} (hDS : D → S) (hRH : R → Hh) (hD : D) (hH : ¬ Hh) :
    S ∧ ¬ R :=
  ⟨hDS hD, fun hR => hH (hRH hR)⟩

theorem compose3 {D S R Hh : Prop} : (D → S) ∧ (S → R) ∧ (R → Hh) → (D → Hh) :=
  fun ⟨h1, h2, h3⟩ hD => h3 (h2 (h1 hD))

theorem chain_holds (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hl : ∀ i < n, P i → P (i + 1)) : P n := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    exact hl k (Nat.lt_succ_self k) (ih fun i hi => hl i (Nat.lt_succ_of_lt hi))

theorem exists_failing_link (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  by_contra hc
  push Not at hc
  exact hn (chain_holds P n h0 hc)

theorem localize (P : ℕ → Prop) (assigned : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n)
    (hasg : ∀ i < n, assigned i → P i → P (i + 1)) :
    ∃ i < n, ¬ assigned i ∧ P i ∧ ¬ P (i + 1) := by
  obtain ⟨i, hi, hPi, hPi1⟩ := exists_failing_link P n h0 hn
  exact ⟨i, hi, fun ha => hPi1 (hasg i hi ha hPi), hPi, hPi1⟩

theorem all_assigned_breach (P : ℕ → Prop) (assigned : ℕ → Prop) (n : ℕ)
    (hall : ∀ i < n, assigned i) (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, assigned i ∧ P i ∧ ¬ P (i + 1) := by
  obtain ⟨i, hi, hPi, hPi1⟩ := exists_failing_link P n h0 hn
  exact ⟨i, hi, hall i hi, hPi, hPi1⟩

theorem localize_hist {H : Type*} (P : ℕ → Set H) (assigned : ℕ → Prop) (n : ℕ) (h : H)
    (h0 : h ∈ P 0) (hn : h ∉ P n) (hasg : ∀ i < n, assigned i → h ∈ P i → h ∈ P (i + 1)) :
    ∃ i < n, ¬ assigned i ∧ h ∈ P i ∧ h ∉ P (i + 1) :=
  localize (fun k => h ∈ P k) assigned n h0 hn hasg

/-- The thermostat chain `D, S, R, Hh`. -/
def thermoChain (D S R Hh : Prop) : ℕ → Prop
  | 0 => D
  | 1 => S
  | 2 => R
  | _ => Hh


theorem subdivide_sound {A Q B : Prop} (h1 : A → Q) (h2 : Q → B) : A → B :=
  fun hA => h2 (h1 hA)

namespace Subdivision

/-- The coarse chain: one link, `True → False`. -/
def coarse : ℕ → Prop := fun k => k = 0

/-- The refined chain: `True → False → False`; the original link is split at stage `1`. -/
def fine : ℕ → Prop := fun k => k = 0

theorem endpoints : (fine 0 ↔ coarse 0) ∧ (fine 2 ↔ coarse 1) := by
  simp [fine, coarse]

theorem coarse_breach : ∃ i < 1, (fun _ => True) i ∧ coarse i ∧ ¬ coarse (i + 1) :=
  all_assigned_breach coarse (fun _ => True) 1 (fun _ _ => trivial) rfl (by simp [coarse])

theorem fine_assigned_hold : ∀ i < 2, i = 1 → fine i → fine (i + 1) := by
  rintro i - rfl h; simp [fine] at h

theorem fine_fails : fine 0 ∧ ¬ fine 2 := by simp [fine]

theorem fine_no_breach : ¬ ∃ i < 2, i = 1 ∧ fine i ∧ ¬ fine (i + 1) := by
  rintro ⟨i, -, rfl, h, -⟩; simp [fine] at h

theorem fine_unassigned_fails : ∃ i < 2, ¬ i = 1 ∧ fine i ∧ ¬ fine (i + 1) :=
  localize fine (· = 1) 2 fine_fails.1 fine_fails.2 fine_assigned_hold

end Subdivision

end Cascade.DutyAssignment.Chain
