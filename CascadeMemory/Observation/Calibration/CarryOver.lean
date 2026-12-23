import Mathlib

/-!
# Carrying a reversal bit between occasions

Reference bit `r`, subject bit `x`; the instrument reports `u = r ^^ a` and `v = x ^^ b`.  Carry-over is `a = b`.

* With carry-over the reports determine whether the two samples differ (`differ_determined`) and not the subject
  (`subject_not_determined`); with the value of the reference given as well, they determine the subject
  (`subject_of_reference`).
* The estimate `r ^^ u ^^ v` equals `x` exactly when `a = b` (`estimate_correct_iff`).
* With the reported `u` in place of `r`, the estimate is the subject report `v` (`circular_certification`).  With
  `r ^^ c` in place of `r`, it errs by `c ^^ a ^^ b` (`certified_estimate`).
-/

namespace Cascade.Observation.Calibration.CarryOver

theorem xor_identity (r x a b : Bool) :
    ((r ^^ a) ^^ (x ^^ b)) = ((r ^^ x) ^^ (a ^^ b)) := by
  cases r <;> cases x <;> cases a <;> cases b <;> rfl

theorem differ_determined (r x a r' x' a' : Bool)
    (hu : (r ^^ a) = (r' ^^ a')) (hv : (x ^^ a) = (x' ^^ a')) :
    (r ^^ x) = (r' ^^ x') := by
  cases r <;> cases x <;> cases a <;> cases r' <;> cases x' <;> cases a' <;> simp_all

theorem subject_not_determined (u v : Bool) :
    ∃ r x a r' x' a', (r ^^ a) = u ∧ (x ^^ a) = v ∧ (r' ^^ a') = u ∧ (x' ^^ a') = v ∧ x ≠ x' :=
  ⟨u, v, false, !u, !v, true, by cases u <;> cases v <;> decide⟩

theorem subject_of_reference (r x a r' x' a' : Bool) (hr : r = r')
    (hu : (r ^^ a) = (r' ^^ a')) (hv : (x ^^ a) = (x' ^^ a')) : x = x' := by
  subst hr
  cases r <;> cases x <;> cases a <;> cases x' <;> cases a' <;> simp_all

theorem estimate_correct_iff (r x a b : Bool) :
    ((r ^^ (r ^^ a)) ^^ (x ^^ b)) = x ↔ a = b := by
  cases r <;> cases x <;> cases a <;> cases b <;> decide

theorem circular_certification (u v : Bool) : ((u ^^ u) ^^ v) = v := by
  cases u <;> cases v <;> rfl

theorem certified_estimate (r x a b c : Bool) :
    (((r ^^ c) ^^ (r ^^ a)) ^^ (x ^^ b)) = (x ^^ ((c ^^ a) ^^ b)) := by
  cases r <;> cases x <;> cases a <;> cases b <;> cases c <;> rfl

end Cascade.Observation.Calibration.CarryOver

/-!
# Two instruments that calibrate on a shared reference

Each reads the reference (claimed `0`, true value `z`) and then the subject `x`.
Instrument `i` has reversal `a i` at calibration and `b i` at the subject; its corrected reading is
`(z ^^ a i) ^^ (x ^^ b i) = x ^^ z ^^ (a i ^^ b i)`.

If the reference is correct and at most one instrument changes, agreement gives the subject (`agree_settles`).  Two
instruments that both change can agree on a wrong answer (`agree_both_change`), and so can two that do not change, when
the reference is wrong (`shared_reference_error`).
-/
namespace Cascade.Observation.Calibration.CarryOver.Mutual

def corrected (z x a b : Bool) : Bool := (z ^^ a) ^^ (x ^^ b)

theorem corrected_eq (z x a b : Bool) : corrected z x a b = ((x ^^ z) ^^ (a ^^ b)) := by
  cases z <;> cases x <;> cases a <;> cases b <;> rfl

theorem agree_both_change :
    corrected false false false true = corrected false false true false ∧
    corrected false false false true = true := by decide

theorem agree_settles (x a₁ b₁ a₂ b₂ : Bool)
    (hbound : ¬ ((a₁ ≠ b₁) ∧ (a₂ ≠ b₂)))
    (hagree : corrected false x a₁ b₁ = corrected false x a₂ b₂) :
    corrected false x a₁ b₁ = x := by
  cases x <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all [corrected]

theorem shared_reference_error :
    let t := fun (z x : Bool) => (corrected z x false false, corrected z x false false)
    t false false = t true true := by decide

end Cascade.Observation.Calibration.CarryOver.Mutual

/-!
# Three instruments: majority and its mirror

For one subject, a history is a subject bit `x` and a change vector `d : Fin 3 → Bool`; its corrected triple is
`triple x d`.  Two histories have the same triple exactly when they are equal or related by the flip
`(x, d) ↦ (¬x, ¬d)` (`triple_eq_iff`), which exchanges "at most one change" and "at least two changes"
(`flip_exchanges`).  Under either of these accounts every triple is possible, and they give opposite subjects
(`every_triple_both`).

* A set of admitted change vectors settles the subject exactly when it never contains both a vector and its complement
  (`account_settles_iff`).
* The triples `001` and `010` of two subjects are excluded when the only possible change is that of one fixed instrument
  (`fixed_exception_refuted`), or when both subjects have the same change vector (`fixed_behavior_refuted`); they are
  possible when the one change may be in different instruments (`moving_exception_feasible`).
* The triple of a subject of known value determines the change vector (`reference_reveals`).
-/
namespace Cascade.Observation.Calibration.CarryOver.Mirror

def triple (x : Bool) (d : Fin 3 → Bool) : Fin 3 → Bool := fun k => x ^^ d k

theorem flip_preserves (x : Bool) (d : Fin 3 → Bool) :
    triple (!x) (fun k => !d k) = triple x d := by
  funext k; simp [triple]

def weight (d : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun k => d k = true).card

theorem flip_exchanges (d : Fin 3 → Bool) :
    weight d ≤ 1 ↔ 2 ≤ weight (fun k => !d k) := by
  revert d; decide

theorem atMostOneChange_determines (x x' : Bool) (d d' : Fin 3 → Bool)
    (hd : weight d ≤ 1) (hd' : weight d' ≤ 1) (h : triple x d = triple x' d') : x = x' := by
  revert x x' d d'; decide

theorem every_triple_both (t : Fin 3 → Bool) :
    ∃ x d x' d', weight d ≤ 1 ∧ 2 ≤ weight d' ∧ triple x d = t ∧ triple x' d' = t ∧ x' = !x := by
  revert t; decide

/-- The change vector whose only change is at instrument `k`. -/
def unit (k : Fin 3) : Fin 3 → Bool := fun j => decide (j = k)

theorem fixed_exception_refuted (k : Fin 3) (x₁ x₂ : Bool) (d₁ d₂ : Fin 3 → Bool)
    (h₁ : d₁ = (fun _ => false) ∨ d₁ = unit k) (h₂ : d₂ = (fun _ => false) ∨ d₂ = unit k) :
    ¬ (triple x₁ d₁ = ![false, false, true] ∧ triple x₂ d₂ = ![false, true, false]) := by
  rintro ⟨e₁, e₂⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    · have a := congrFun e₁ 0; have b := congrFun e₁ 1; have c := congrFun e₁ 2
      have a' := congrFun e₂ 0; have b' := congrFun e₂ 1; have c' := congrFun e₂ 2
      fin_cases k <;> cases x₁ <;> cases x₂ <;> simp_all [triple, unit]

theorem moving_exception_feasible :
    triple false (unit 2) = ![false, false, true] ∧ triple false (unit 1) = ![false, true, false] := by
  constructor <;> funext j <;> fin_cases j <;> rfl

theorem fixed_behavior_refuted (x₁ x₂ : Bool) (d : Fin 3 → Bool) :
    ¬ (triple x₁ d = ![false, false, true] ∧ triple x₂ d = ![false, true, false]) := by
  rintro ⟨e₁, e₂⟩
  have a := congrFun e₁ 0; have b := congrFun e₁ 1
  have a' := congrFun e₂ 0; have b' := congrFun e₂ 1
  cases x₁ <;> cases x₂ <;> simp_all [triple]

theorem flip_preserves_difference (x₁ x₂ : Bool) : ((!x₁) ^^ (!x₂)) = (x₁ ^^ x₂) := by
  cases x₁ <;> cases x₂ <;> rfl

theorem reference_reveals (z : Bool) (d d' : Fin 3 → Bool)
    (h : triple z d = triple z d') : d = d' := by
  funext k; have := congrFun h k; simp [triple] at this; exact this

theorem triple_eq_iff (x x' : Bool) (d d' : Fin 3 → Bool) :
    triple x d = triple x' d' ↔ (x = x' ∧ d = d') ∨ (x' = !x ∧ d' = fun k => !d k) := by
  constructor
  · intro h
    cases x <;> cases x'
    · left; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simpa [triple] using this
    · right; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simp [triple] at this; simp [this]
    · right; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simp [triple] at this; simp [this]
    · left; refine ⟨rfl, ?_⟩; funext k; have := congrFun h k; simpa [triple] using this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (flip_preserves x d).symm

theorem account_settles_iff (D : Set (Fin 3 → Bool)) :
    (∀ x x' d d', d ∈ D → d' ∈ D → triple x d = triple x' d' → x = x') ↔
      ∀ d ∈ D, (fun k => !d k) ∉ D := by
  constructor
  · intro h d hd hd'
    have := h false true d (fun k => !d k) hd hd' (by
      rw [triple_eq_iff]; right; exact ⟨rfl, rfl⟩)
    exact absurd this (by decide)
  · intro h x x' d d' hd hd' e
    rcases (triple_eq_iff x x' d d').1 e with ⟨hx, _⟩ | ⟨_, rfl⟩
    · exact hx
    · exact absurd hd' (h d hd)

theorem mirror_account (D : Set (Fin 3 → Bool)) (x : Bool) (d : Fin 3 → Bool) (hd : d ∈ D) :
    (fun k => !d k) ∈ (fun e => fun k => !e k) '' D ∧ triple (!x) (fun k => !d k) = triple x d :=
  ⟨⟨d, hd, rfl⟩, flip_preserves x d⟩

end Cascade.Observation.Calibration.CarryOver.Mirror
