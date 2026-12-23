import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Cascade.Answer.Field
import Cascade.Observation

/-!
# What a comparison of two attributions warrants

`C` is the relation of permitted pairs (specified value, installed or observed value).  `J` is the set of pairs
compatible with the evidence.  A *warranted violation* is `J` nonempty and disjoint from `C`; a *warranted conformance*
is `J` nonempty and inside `C`.

* `violation_of_refinement`: a warranted violation persists on every nonempty part of the evidence.
  When the forbidden pairs are those of `D` outside `K`, a violation is warranted exactly when `J` is a nonempty part of
  `D \ K`, and conformance when `J` is nonempty and meets `D` only inside `K` (`warranted_of_relieved_iff`).
  `conformance_admission_erases`: admitting only the permitted pairs leaves no warranted violation.
* `crossed_violation`, `crossed_drawing_open`, `crossed_installation_open`: evidence that two outlets differ settles a
  violation while each outlet stays open.  Under the reversed correspondence the same evidence conforms
  (`crossed_conforms_reversed`).
* `someOpen_violates`, `someOpen_not_located`: one of two valves is open, and neither is open in every case.  A report
  that the target is open, a report that the neighbour is open under a law that the two valves agree, or, when one of
  the two is open, a reading that the neighbour is closed locates the fault at the target (`anchored_target`,
  `coupled_neighbour_settles`, `located_by_elimination`).  A report that the neighbour is open leaves the target open
  to either value when nothing else is given (`anchored_neighbour_open`).
* `singleton_violation_located`: evidence that fixes the case completely locates a violation at one component.
* `shortfall_settled`, `filter_share_open`, `midpoint_fixes_valve`: supply and inlet pressures settle a shortfall and
  leave the filter's share of the drop open; a reading between filter and valve fixes the valve's share.
* `chain_licenses`, `agreement_leaves_physical_open`: licences for configuration, control and calibration compose to one
  from declaration to indication, while agreement of declaration and indication leaves the physical value open.
-/

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open Cascade Cascade.Answer

section General

variable {S I : Type}

/-- Evidence-admitted pairs are nonempty and none is permitted.  Which pairs may enter `J`, and the relation `C`, are
supplied. -/
def WarrantedViolation (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ∩ C = ∅

/-- Evidence-admitted pairs are nonempty and all are permitted. -/
def WarrantedConformance (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ⊆ C

theorem violation_of_refinement {J J' C : Set (S × I)} (h : WarrantedViolation J C)
    (sub : J' ⊆ J) (ne : J'.Nonempty) : WarrantedViolation J' C :=
  ⟨ne, Set.eq_empty_of_subset_empty (h.2 ▸ Set.inter_subset_inter_left C sub)⟩

theorem warranted_of_relieved_iff (J D K : Set (S × I)) :
    (WarrantedViolation J (D \ K)ᶜ ↔ J.Nonempty ∧ J ⊆ D \ K) ∧
      (WarrantedConformance J (D \ K)ᶜ ↔ J.Nonempty ∧ J ∩ D ⊆ K) := by
  refine ⟨and_congr_right fun _ => ?_, and_congr_right fun _ => ?_⟩
  · rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_compl_right_iff_subset]
  · exact forall_congr' fun p => by simp only [Set.mem_compl_iff, Set.mem_diff, Set.mem_inter_iff]; tauto

theorem conformance_admission_erases (J C : Set (S × I)) :
    ¬ WarrantedViolation (J ∩ C) C := by
  rintro ⟨⟨p, hpJ, hpC⟩, hempty⟩
  have : p ∈ (J ∩ C) ∩ C := ⟨⟨hpJ, hpC⟩, hpC⟩
  rw [hempty] at this
  exact this

end General

section Crossed

/-- Permitted: installed outlet equals specified outlet under the identity port correspondence. -/
def sameOutlet : Set (Bool × Bool) := {p | p.1 = p.2}

/-- Permitted under the reversed port correspondence. -/
def reversedOutlet : Set (Bool × Bool) := {p | p.1 = !p.2}

/-- Evidence: the installed route crosses the drawn one, nothing more. -/
def crossed : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem tf_mem : ((true, false) : Bool × Bool) ∈ crossed := by simp [crossed]
theorem ft_mem : ((false, true) : Bool × Bool) ∈ crossed := by simp [crossed]

theorem crossed_violation : WarrantedViolation crossed sameOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  ext p; simp [crossed, sameOutlet]

theorem crossed_drawing_open : Field.Underdetermined crossed Prod.fst :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

theorem crossed_installation_open : Field.Underdetermined crossed Prod.snd :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

theorem crossed_conforms_reversed : WarrantedConformance crossed reversedOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  rintro ⟨a, b⟩ h
  simp [crossed, reversedOutlet] at *
  cases a <;> cases b <;> simp_all

end Crossed

section TwoValves

/-- `true` = open. Both valves are required closed. -/
def allClosed : Set (Fin 2 → Bool) := {v | ∀ i, v i = false}

/-- A reliable "open" report whose subject is one of the two valves, unidentified. -/
def someOpen : Set (Fin 2 → Bool) := {v | ∃ i, v i = true}

/-- Located at valve `i`: in every surviving case valve `i` is outside its permission. -/
def LocatedAt (J : Set (Fin 2 → Bool)) (i : Fin 2) : Prop := ∀ v ∈ J, v i = true

theorem someOpen_violates : someOpen.Nonempty ∧ someOpen ∩ allClosed = ∅ := by
  refine ⟨⟨fun _ => true, 0, rfl⟩, ?_⟩
  ext v; simp only [someOpen, allClosed, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨i, hi⟩ h; simp [h i] at hi

theorem someOpen_not_located : ∀ i, ¬ LocatedAt someOpen i := by
  intro i h
  fin_cases i
  · exact absurd (h ![false, true] ⟨1, rfl⟩) (by decide)
  · exact absurd (h ![true, false] ⟨0, rfl⟩) (by decide)

theorem anchored_target : LocatedAt {v | v 0 = true} 0 := fun _ h => h

theorem anchored_neighbour_open :
    Field.Underdetermined {v : Fin 2 → Bool | v 1 = true} (fun v => v 0) :=
  ⟨![true, true], rfl, ![false, true], rfl, by decide⟩

theorem coupled_neighbour_settles :
    LocatedAt ({v | v 1 = true} ∩ {v | v 0 = v 1}) 0 := by
  rintro v ⟨h1, h01⟩
  simp only [Set.mem_setOf_eq] at h1 h01
  rw [h01, h1]

theorem located_by_elimination : LocatedAt (someOpen ∩ {v | v 1 = false}) 0 := by
  rintro v ⟨⟨i, hi⟩, h1⟩
  simp only [Set.mem_setOf_eq] at h1
  fin_cases i
  · exact hi
  · simp_all

end TwoValves

section Location

variable {ι : Type} {X : ι → Type}

theorem singleton_violation_located (v : ∀ i, X i) (P : ∀ i, Set (X i))
    (h : {v} ∩ {w | ∀ i, w i ∈ P i} = ∅) : ∃ i, ∀ w ∈ ({v} : Set (∀ i, X i)), w i ∉ P i := by
  by_contra hc
  push Not at hc
  exact (h ▸ ⟨rfl, fun i => by obtain ⟨w, rfl, hw⟩ := hc i; exact hw⟩ : v ∈ (∅ : Set (∀ i, X i)))

end Location

section Shortfall

/-- Pressures along one path on one occasion: supply `s`, drops on the line, at the filter and
at the valve, all nonnegative; the inlet pressure is what remains. -/
structure PathState where
  s : ℚ
  line : ℚ
  filter : ℚ
  valve : ℚ
  line_nn : 0 ≤ line
  filter_nn : 0 ≤ filter
  valve_nn : 0 ≤ valve

def PathState.inlet (x : PathState) : ℚ := x.s - x.line - x.filter - x.valve

/-- Evidence on one occasion: supply 60 at the branch point, inlet 8. -/
def endpoints : Set PathState := {x | x.s = 60 ∧ x.inlet = 8}

theorem shortfall_settled : ∀ x ∈ endpoints, x.inlet ∉ Set.Icc (40 : ℚ) 60 := by
  rintro x ⟨_, h⟩; rw [h]; norm_num

def allFilter : PathState := ⟨60, 0, 52, 0, le_refl _, by norm_num, le_refl _⟩
def allValve : PathState := ⟨60, 0, 0, 52, le_refl _, le_refl _, by norm_num⟩

theorem filter_share_open : Field.Underdetermined endpoints PathState.filter :=
  ⟨allFilter, ⟨rfl, by norm_num [PathState.inlet, allFilter]⟩,
   allValve, ⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [allFilter, allValve]⟩

theorem midpoint_fixes_valve (m : ℚ) :
    ∀ x ∈ {x : PathState | x ∈ endpoints ∧ x.s - x.line - x.filter = m}, x.valve = m - 8 := by
  rintro x ⟨⟨_, hin⟩, hm⟩
  simp only [PathState.inlet] at hin
  linarith

end Shortfall

section FourValues

/-- Four readings of one quantity: what was declared, the setting actually in use, the
physical value, and the indication. -/
structure Readings (X : Type) where
  declared : X
  setting : X
  physical : X
  indication : X

variable {X : Type}

/-- A passage from reading `a` to reading `b` is licensed on a family when `b` equals `a` in
every admitted case. -/
def Licenses (Γ : Set (Readings X)) (a b : Readings X → X) : Prop := ∀ w ∈ Γ, b w = a w

theorem Licenses.trans {Γ : Set (Readings X)} {a b c : Readings X → X}
    (hab : Licenses Γ a b) (hbc : Licenses Γ b c) : Licenses Γ a c :=
  fun w hw => (hbc w hw).trans (hab w hw)

theorem chain_licenses (Γ : Set (Readings X))
    (config : Licenses Γ Readings.declared Readings.setting)
    (control : Licenses Γ Readings.setting Readings.physical)
    (calib : Licenses Γ Readings.physical Readings.indication) :
    Licenses Γ Readings.declared Readings.indication :=
  (config.trans control).trans calib

theorem agreement_leaves_physical_open :
    Licenses {w : Readings Bool | w.indication = w.declared} Readings.declared Readings.indication ∧
    Field.Underdetermined {w : Readings Bool | w.indication = w.declared} Readings.physical :=
  ⟨fun _ h => h, ⟨false, false, false, false⟩, rfl, ⟨false, false, true, false⟩, rfl,
    by decide⟩

end FourValues

end Cascade.DutyAssignment.Services.WarrantedComparison
