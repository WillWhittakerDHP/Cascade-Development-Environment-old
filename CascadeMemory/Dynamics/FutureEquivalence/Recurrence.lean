import Mathlib.Tactic

/-!
# Recurrence relative to a notion of state

1. **Observational state.**  For an autonomous deterministic law `f` with an observable `h`, the
   future-equivalence `FutEq f h` (same observation now and after every number of steps) is the
   coarsest equivalence that refines `h` and is carried along by `f` (`futEq_isCongr`, `isCongr_le_futEq`).  A return
   in *any* such congruence forces the observed future to repeat (`observed_repeat_of_return`); a return in
   `FutEq` is *equivalent* to the observed future repeating (`futEq_return_iff`); a return of the
   bare observation forces nothing (`Examples.Lamp.obs_return_no_repeat`).
2. **The lamp.**  A toggle, a four-stage controller showing parity and a counter showing parity give
   the same lamp history (`Examples.Lamp.same_history`); full states return after 2, after 4 (not 2), never;
   all three return after 2 in `FutEq` (`Examples.Lamp.futEq_returns_two`).  Under a finer observable the controller
   returns in `FutEq` after 4 and not after 2 (`Examples.Lamp.finer_observation_separates`).
3. **Laws that change with the occasion.**  `x (n+1) = F n (x n)`: a return repeats for as
   many steps as the laws in force agree, at the corresponding occasions, at the present visited
   (`return_repeats_iff`).  If the law depends on a hidden phase of period `q`, a return after a multiple of `q` steps
   repeats (`repeat_of_hidden_phase`).
   A full return under a mismatched law need not repeat (`return_mismatched_law`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

/-! ## 1. Observational state -/

section Observational
variable {X O : Type} (f : X → X) (h : X → O)

/-- Future-equivalence: the same observation now and after every number of steps.  It is
`Withdrawal.Ledgers.EntryLedger.Fut` with `f` as the only operation (`futEq_iff_fut`, in
`Dynamics/FutureEquivalence/BoundedTests.lean`). -/
def FutEq (x y : X) : Prop := ∀ k, h (f^[k] x) = h (f^[k] y)

/-- A relation that refines the observation and is carried along by the law. -/
def IsCongr (r : X → X → Prop) : Prop :=
  (∀ x y, r x y → h x = h y) ∧ (∀ x y, r x y → r (f x) (f y))

theorem futEq_isCongr : IsCongr f h (FutEq f h) := by
  refine ⟨fun x y hxy => by simpa using hxy 0, fun x y hxy k => ?_⟩
  have := hxy (k + 1)
  simpa [Function.iterate_succ_apply] using this

theorem isCongr_le_futEq {r : X → X → Prop} (hr : IsCongr f h r) {x y : X} (hxy : r x y) :
    FutEq f h x y := by
  intro k
  induction k generalizing x y with
  | zero => simpa using hr.1 x y hxy
  | succ k ih =>
    simpa [Function.iterate_succ_apply] using ih (hr.2 x y hxy)

theorem observed_repeat_of_return {r : X → X → Prop} (hr : IsCongr f h r) (x₀ : X) {i j : ℕ}
    (hret : r (f^[i] x₀) (f^[j] x₀)) : ∀ k, h (f^[i + k] x₀) = h (f^[j + k] x₀) := by
  intro k
  have := isCongr_le_futEq f h hr hret k
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm k i,
    Nat.add_comm k j] at this

theorem futEq_return_iff (x₀ : X) (i j : ℕ) :
    FutEq f h (f^[i] x₀) (f^[j] x₀) ↔ ∀ k, h (f^[i + k] x₀) = h (f^[j + k] x₀) := by
  unfold FutEq
  constructor <;> intro H k <;> have := H k <;>
    simpa [← Function.iterate_add_apply, Nat.add_comm] using this

end Observational

/-! ## 2. The lamp -/

namespace Examples.Lamp

def toggle : Bool → Bool := not
def tObs : Bool → Bool := id

def ctrl : Fin 4 → Fin 4 := fun s => s + 1
def cObs : Fin 4 → Bool := fun s => decide (s.val % 2 = 1)

def counter : ℕ → ℕ := Nat.succ
def nObs : ℕ → Bool := fun n => decide (n % 2 = 1)

theorem toggle_iter (n : ℕ) : toggle^[n] false = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [toggle, h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [toggle, h, this]

theorem ctrl_iter (n : ℕ) : (ctrl^[n] 0).val = n % 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [ctrl, Fin.val_add, ih]
    show (n % 4 + 1 % 4) % 4 = (n + 1) % 4
    omega

theorem counter_iter (n : ℕ) : counter^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem same_history (n : ℕ) :
    tObs (toggle^[n] false) = cObs (ctrl^[n] 0) ∧ cObs (ctrl^[n] 0) = nObs (counter^[n] 0) := by
  refine ⟨?_, ?_⟩
  · simp only [tObs, id, toggle_iter, cObs, ctrl_iter]
    congr 1; apply propext; omega
  · simp only [cObs, ctrl_iter, nObs, counter_iter]
    congr 1; apply propext; omega

theorem toggle_full_return (n : ℕ) : toggle^[n + 2] false = toggle^[n] false := by
  rw [toggle_iter, toggle_iter]; congr 1; apply propext; omega

theorem ctrl_full_return (n : ℕ) : ctrl^[n + 4] 0 = ctrl^[n] 0 ∧ ctrl^[n + 2] 0 ≠ ctrl^[n] 0 := by
  refine ⟨Fin.ext ?_, fun h => ?_⟩
  · rw [ctrl_iter, ctrl_iter]; omega
  · have := congrArg Fin.val h
    rw [ctrl_iter, ctrl_iter] at this; omega

theorem counter_no_return {i j : ℕ} (hij : i < j) : counter^[i] 0 ≠ counter^[j] 0 := by
  rw [counter_iter, counter_iter]; omega

theorem futEq_returns_two (n : ℕ) :
    FutEq toggle tObs (toggle^[n] false) (toggle^[n + 2] false) ∧
    FutEq ctrl cObs (ctrl^[n] 0) (ctrl^[n + 2] 0) ∧
    FutEq counter nObs (counter^[n] 0) (counter^[n + 2] 0) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show tObs (toggle^[k] (toggle^[n] false)) = tObs (toggle^[k] (toggle^[n + 2] false))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, toggle_iter, toggle_iter]
    have : (k + (n + 2)) % 2 = (k + n) % 2 := by omega
    rw [this]
  · simp only [← Function.iterate_add_apply, cObs, ctrl_iter]
    have : (k + (n + 2)) % 4 % 2 = (k + n) % 4 % 2 := by omega
    rw [this]
  · show nObs (counter^[k] (counter^[n] 0)) = nObs (counter^[k] (counter^[n + 2] 0))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, counter_iter, counter_iter]
    have : (k + (n + 2)) % 2 = (k + n) % 2 := by omega
    simp only [nObs, this]

/-- The parity of the stage, and whether the stage is at least 2. -/
def cObs2 : Fin 4 → Bool × Bool := fun s => (decide (s.val % 2 = 1), decide (2 ≤ s.val))

theorem finer_observation_separates (n : ℕ) :
    ¬ FutEq ctrl cObs2 (ctrl^[n] 0) (ctrl^[n + 2] 0) ∧
    FutEq ctrl cObs2 (ctrl^[n] 0) (ctrl^[n + 4] 0) := by
  refine ⟨fun H => ?_, fun k => ?_⟩
  · have := H 0
    simp only [Function.iterate_zero, id, cObs2, ctrl_iter, Prod.mk.injEq] at this
    have h2 := this.2
    rcases Nat.lt_or_ge (n % 4) 2 with hl | hl
    · have : ¬ (2 ≤ n % 4) := by omega
      have h' : 2 ≤ (n + 2) % 4 := by omega
      simp [this, h'] at h2
    · have h' : ¬ (2 ≤ (n + 2) % 4) := by omega
      simp [hl, h'] at h2
  · simp only [← Function.iterate_add_apply, cObs2, ctrl_iter]
    have : (k + (n + 4)) % 4 = (k + n) % 4 := by omega
    rw [this]

theorem obs_return_no_repeat :
    ∃ (f : Fin 3 → Fin 3) (h : Fin 3 → Bool),
      h (f^[1] 0) = h (f^[2] 0) ∧ h (f^[2] 0) ≠ h (f^[3] 0) := by
  refine ⟨fun s => s + 1, fun s => decide (s = 0), ?_, ?_⟩ <;> decide

end Examples.Lamp

/-! ## 3. Laws that change with the occasion -/

section NonAutonomous
variable {X : Type}

theorem return_repeats_iff {F : ℕ → X → X} {x : ℕ → X} (hx : ∀ n, x (n + 1) = F n (x n)) {i j m : ℕ}
    (hret : x i = x j) :
    (∀ k ≤ m, x (i + k) = x (j + k)) ↔ ∀ k < m, F (i + k) (x (i + k)) = F (j + k) (x (i + k)) := by
  constructor
  · intro h k hk
    have := h (k + 1) hk
    rwa [← Nat.add_assoc, ← Nat.add_assoc, hx, hx, ← h k hk.le] at this
  · intro h k hk
    induction k with
    | zero => exact hret
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hx, hx, h k hk, ih (by omega)]

theorem return_mismatched_law :
    ∃ (F : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, x (n + 1) = F n (x n)) ∧ x 0 = x 2 ∧
      x 1 ≠ x 3 := by
  refine ⟨fun n b => if n = 2 then !b else b, fun n => decide (3 ≤ n), fun n => ?_, rfl, by decide⟩
  by_cases h : n = 2
  · subst h; rfl
  · simp only [h, ite_false]
    congr 1; apply propext; omega

theorem repeat_of_hidden_phase {P : Type} (G : P → X → X) (p : ℕ → P) (q : ℕ)
    (hp : ∀ n, p (n + q) = p n) (x : ℕ → X) (hx : ∀ n, x (n + 1) = G (p n) (x n)) {i j : ℕ}
    (hij : i ≤ j) (hq : q ∣ j - i) (hret : x i = x j) : ∀ k, x (i + k) = x (j + k) := by
  have hpm : ∀ n m, p (n + m * q) = p n := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  obtain ⟨m, hm⟩ := hq
  refine fun k => (return_repeats_iff (F := fun n => G (p n)) hx hret).2 (fun k _ => ?_) k le_rfl
  have : j + k = (i + k) + m * q := by
    have := Nat.sub_add_cancel hij; rw [Nat.mul_comm] at hm; omega
  simp only [this, hpm]

end NonAutonomous

end Cascade.Dynamics.FutureEquivalence
