import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod
import CascadeMemory.Inspection.HiddenConditions.DrainFixture

/-!
# A seal and a check valve in series

**The model.**  The fixture route holds two members in series: the trap (a retained water seal, a quantity
`Depth = Fin 4`) and a backwater check valve (`closes` or `stuck`).  Gas reaches the room through the fixture route only
if both pass it; a loose cleanout plug is a parallel route.  Context: whether the sewer side carries gas on the
occasion.  In `Inspection/HiddenConditions/DrainFixture.lean`, whose `Depth`, `Plug`, `Vent`, `Sewer` and exterior side
`Outside` are used here, there is no valve and every route has one part.

* Local passage meanings, in the direction from sewer to room: the trap passes gas iff `depth = 0`; the valve iff
  `stuck`; the plug iff `loose`; the vent iff `clear`.
* Organization: `orgOut = [[trap, check], [cleanout]]` (vent terminates outdoors); `orgIn` adds `[vent]`.
* Whole condition `isolates org x`: every route contains a member that does not pass.  Under `orgOut` it is
  `(trap sealed ∨ valve closes) ∧ plug seated` (`isolates_orgOut_eq`), which no conjunction of part predicates expresses
  (`isolates_not_partwise`).
* Readout `odor`, test act `test`, interface `gasAtFixture`, the two laws and the tolerance as in
  `Inspection/HiddenConditions/DrainFixture.lean`, with the valve criterion `closes`.

Every combination of part values is admitted (`every_inside_admitted`).  The laws exclude a failed test charge and a
missed odor (the latter is admitted in `ΓLimit`), and until section 6 the parts do not change.

**Results for `orgOut`.**

* Without a test, no odor leaves the seal and the whole open (`untested_quiet_open`).  With one, no odor settles the
  whole, the plug, and that the trap is sealed or the valve closes, and leaves the seal and the valve open
  (`tested_quiet`); if the valve is also seen to be stuck, the seal is settled (`valve_observation_resolves`).  Odor
  settles that the whole fails and leaves the seal, the valve and the plug open (`tested_odor`).
* With detection that may miss gas, a test with no odor leaves the whole open and one with odor settles its failure
  (`limit_asymmetry`).
* The whole can isolate with a dry trap on its route, behind a closing valve (`all_closed_rule_fails`).  Acceptable
  parts isolate under `orgOut` and need not under `orgIn` (`organization_decides`).
* A test with no odor settles isolation on its own occasion and not on a later one, when the trap may lose one unit;
  with the trap tolerance it settles the later one too (`later_needs_tolerance`).

**The act's place.**  With the act on the hidden side the fixture value is an interface that amalgamates the whole
family (`amalg_actInside`).  With the act on the exterior side no single-valued interface of any type does
(`RouteCriterion.silent_charge_obstructs`, for every organization under which some charged inside isolates, such as
`orgOut`): an obstruction relative to that split, not to the question (`whole_family_field`, `tested_quiet`).  Across
that split the charge law is the relation `Cascade.Assembly.NonDifunctional.K` (`Drain.charge_law_is_K`).
-/

namespace Cascade.Inspection.HiddenConditions.SealAndCheckValve

open Cascade.Answer Cascade.Family Cascade.Assembly

inductive Check | closes | stuck
  deriving DecidableEq, Repr

instance : Fintype Check := ⟨{.closes, .stuck}, by intro x; cases x <;> simp⟩

structure Inside where
  depth : Drain.Depth
  check : Check
  plug : Drain.Plug
  vent : Drain.Vent
  sewer : Drain.Sewer
  deriving DecidableEq, Repr

def Inside.equiv : Inside ≃ Drain.Depth × Check × Drain.Plug × Drain.Vent × Drain.Sewer where
  toFun x := (x.depth, x.check, x.plug, x.vent, x.sewer)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Inside := Fintype.ofEquiv _ Inside.equiv.symm

inductive Part | trap | check | cleanout | vent
  deriving DecidableEq, Repr

def passes : Part → Inside → Bool
  | .trap, x => x.depth == 0
  | .check, x => x.check == .stuck
  | .cleanout, x => x.plug == .loose
  | .vent, x => x.vent == .clear

abbrev Org := List (List Part)

def orgOut : SealAndCheckValve.Org := [[.trap, .check], [.cleanout]]
def orgIn : SealAndCheckValve.Org := [[.trap, .check], [.cleanout], [.vent]]

def isolates (org : SealAndCheckValve.Org) (x : Inside) : Bool := org.all (fun r => r.any (fun p => !passes p x))
def gasAtFixture (org : SealAndCheckValve.Org) (x : Inside) : Bool := x.sewer == .charged && !isolates org x

def trapSealed (x : Inside) : Bool := x.depth != 0
def trapOK (x : Inside) : Bool := decide (2 ≤ x.depth.val)
def allPartsOK (x : Inside) : Bool :=
  trapOK x && x.check == .closes && x.plug == .seated && x.vent == .clear
def allClosed (x : Inside) : Bool :=
  !passes .trap x && !passes .check x && !passes .cleanout x && !passes .vent x

def lawful (org : SealAndCheckValve.Org) (m : Inside × Drain.Outside) : Bool :=
  (m.2.odor == gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

/-- The admitted situations: one current inside with an exterior record.  A change of the inside by the charge is not
represented. -/
def Γ (org : SealAndCheckValve.Org) : Set (Inside × Drain.Outside) := {m | lawful org m = true}

instance (org : SealAndCheckValve.Org) (m : Inside × Drain.Outside) : Decidable (m ∈ Γ org) :=
  inferInstanceAs (Decidable (lawful org m = true))

def ev (t o : Bool) (m : Inside × Drain.Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (ev t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def xs (d : Drain.Depth) (c : Check) (p : Drain.Plug) (v : Drain.Vent) (s : Drain.Sewer) : Inside := ⟨d, c, p, v, s⟩

/-! ## 1. Admission retains faults; the whole criterion is not partwise -/

theorem every_inside_admitted (org : SealAndCheckValve.Org) (x : Inside) : ∃ y, (x, y) ∈ Γ org :=
  ⟨⟨false, gasAtFixture org x⟩, by simp [Γ, lawful]⟩

theorem isolates_orgOut_eq (x : Inside) :
    isolates orgOut x = ((trapSealed x || x.check == .closes) && x.plug == .seated) := by
  revert x; decide

theorem isolates_not_partwise :
    ¬ ∃ (a : Drain.Depth → Bool) (b : Check → Bool) (c : Drain.Plug → Bool) (d : Drain.Vent → Bool)
        (e : Drain.Sewer → Bool), ∀ x : Inside,
        isolates orgOut x = (a x.depth && b x.check && c x.plug && d x.vent && e x.sewer) := by
  rintro ⟨a, b, c, d, e, h⟩
  have h1 : (a 0 && b .closes && c .seated && d .clear && e .quiet) = «true» := by
    exact (h (xs 0 .closes .seated .clear .quiet)).symm.trans
      (by decide : isolates orgOut (xs 0 .closes .seated .clear .quiet) = true)
  have h2 : (a 2 && b .stuck && c .seated && d .clear && e .quiet) = «true» := by
    exact (h (xs 2 .stuck .seated .clear .quiet)).symm.trans
      (by decide : isolates orgOut (xs 2 .stuck .seated .clear .quiet) = true)
  have h3 : (a 0 && b .stuck && c .seated && d .clear && e .quiet) = «false» := by
    exact (h (xs 0 .stuck .seated .clear .quiet)).symm.trans
      (by decide : isolates orgOut (xs 0 .stuck .seated .clear .quiet) = false)
  simp only [Bool.and_eq_true] at h1 h2
  rw [h1.1.1.1.1, h2.1.1.1.2, h1.1.1.2, h1.1.2, h1.2] at h3
  simp at h3

/-! ## 2. What a reading settles, with and without a test -/

theorem untested_quiet_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (isolates orgOut ∘ Prod.fst) :=
  ⟨⟨(xs 0 .closes .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .stuck .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩⟩

theorem seal_not_identified :
    ¬ ∃ f : Drain.Outside → Bool,
      f (⟨false, false⟩ : Drain.Outside) = trapSealed (xs 0 .closes .seated .clear .quiet) ∧
        f (⟨false, false⟩ : Drain.Outside) = trapSealed (xs 2 .closes .seated .clear .quiet) :=
  Cascade.Abstraction.nonidentifiable (W := Inside × Drain.Outside) Prod.snd (trapSealed ∘ Prod.fst)
    (w₁ := (xs 0 .closes .seated .clear .quiet, ⟨false, false⟩))
    (w₂ := (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩)) rfl (by decide)

theorem tested_quiet :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false))
        (fun m => trapSealed m.1 || m.1.check == .closes) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.plug) .seated ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.check) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapOK ∘ Prod.fst) := by
  have w : (xs 2 .closes .seated .clear .charged, (⟨true, false⟩ : Drain.Outside)) ∈
      restrict (Γ orgOut) (ev true false) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩, ⟨⟨_, w⟩, ?_⟩, ⟨⟨_, w⟩, ?_⟩,
    ⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .stuck .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 1 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩⟩ <;>
  · rintro ⟨x, y⟩ hm; revert x y hm; decide

theorem tested_odor :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.check) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.plug) := by
  have w : (xs 0 .stuck .seated .clear .charged, (⟨true, true⟩ : Drain.Outside)) ∈
      restrict (Γ orgOut) (ev true true) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

theorem valve_observation_resolves :
    Field.Underdetermined
        (restrict (Γ orgOut) (fun m => ev true false m ∧ m.1.check = .closes))
        (trapSealed ∘ Prod.fst) ∧
      Field.Determined
        (restrict (Γ orgOut) (fun m => ev true false m ∧ m.1.check = .stuck))
        (trapSealed ∘ Prod.fst) «true» := by
  refine ⟨⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 2 .stuck .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

/-! ## 3. Detection that may miss gas -/

def lawfulLimit (org : SealAndCheckValve.Org) (m : Inside × Drain.Outside) : Bool :=
  (!m.2.odor || gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def ΓLimit (org : SealAndCheckValve.Org) : Set (Inside × Drain.Outside) := {m | lawfulLimit org m = true}

instance (org : SealAndCheckValve.Org) (m : Inside × Drain.Outside) : Decidable (m ∈ ΓLimit org) :=
  inferInstanceAs (Decidable (lawfulLimit org m = true))

theorem limit_asymmetry :
    Field.Underdetermined (restrict (ΓLimit orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (ΓLimit orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst)
        «false» := by
  refine ⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

/-! ## 4. All-parts rules and organization -/

theorem all_closed_rule_fails :
    (∀ x, allClosed x = true → isolates orgOut x = true) ∧
      isolates orgOut (xs 0 .closes .seated .blocked .quiet) = true ∧
      allClosed (xs 0 .closes .seated .blocked .quiet) = «false» := by decide

theorem organization_decides :
    (∀ x, allPartsOK x = true → isolates orgOut x = true) ∧
      allPartsOK (xs 2 .closes .seated .clear .quiet) = true ∧
      isolates orgIn (xs 2 .closes .seated .clear .quiet) = false ∧
      isolates orgOut (xs 0 .closes .seated .blocked .quiet) = true ∧
      allPartsOK (xs 0 .closes .seated .blocked .quiet) = «false» := by decide

/-! ## 5. Amalgamation with the act on the hidden side -/

/-- The split with the act on the hidden side: inside `(parts and context, test)`, outside the odor reading, interface
the fixture value. -/
def actInside (org : SealAndCheckValve.Org) : PreSurgery (Γ org) (Inside × Bool) Bool Bool where
  ins m := (m.1, m.2.test)
  out m := m.2.odor
  ι p := gasAtFixture org p.1
  κ := id
  compat m hm := by
    change lawful org m = true at hm
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm
    exact hm.1.symm

theorem amalg_actInside (org : SealAndCheckValve.Org) : Amalg (actInside org) := by
  rintro ⟨x, y⟩ hm ⟨x', y'⟩ _ he
  refine ⟨(x, ⟨y.test, y'.odor⟩), ?_, rfl, rfl⟩
  change gasAtFixture org x = y'.odor at he
  change lawful org (x, y) = true at hm
  change lawful org (x, ⟨y.test, y'.odor⟩) = true
  simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm ⊢
  exact ⟨he.symm, hm.2⟩

theorem whole_family_field (org : SealAndCheckValve.Org) {A : Type} (q : Inside × Bool → A) (o : Bool → Prop) :
    Field (restrict (Γ org) (fun m => m.2.test = true ∧ o m.2.odor)) (q ∘ (actInside org).ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ org, o m.2.odor ∧ m.2.odor = v},
        Field (restrict (Γ org) (fun m => m.2.test = true ∧ gasAtFixture org m.1 = v))
          (q ∘ (actInside org).ins) :=
  field_of_amalg (actInside org) (amalg_actInside org) q (fun p => p.2 = true) o

/-! ## 6. Evidence on one occasion, a question on a later one -/

/-- Situations `((parts and context at a, trap depth at b), exterior record at a)`.  Valve and plug persist, and between
`a` and `b` the trap loses at most one unit and gains none. -/
def lawfulLater (org : SealAndCheckValve.Org) (m : (Inside × Drain.Depth) × Drain.Outside) : Bool :=
  lawful org (m.1.1, m.2) && decide (m.1.2.val ≤ m.1.1.depth.val) &&
    decide (m.1.1.depth.val ≤ m.1.2.val + 1)

def ΓLater (org : SealAndCheckValve.Org) : Set ((Inside × Drain.Depth) × Drain.Outside) :=
  {m | lawfulLater org m = true}

instance (org : SealAndCheckValve.Org) (m : (Inside × Drain.Depth) × Drain.Outside) : Decidable (m ∈ ΓLater org) :=
  inferInstanceAs (Decidable (lawfulLater org m = true))

/-- Isolation at the later occasion. -/
def isolatesLater (org : SealAndCheckValve.Org) (m : (Inside × Drain.Depth) × Drain.Outside) : Bool :=
  isolates org { m.1.1 with depth := m.1.2 }

def evL (t o : Bool) (m : (Inside × Drain.Depth) × Drain.Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (evL t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem later_needs_tolerance :
    Field.Determined (restrict (ΓLater orgOut) (evL true false))
        (fun m => isolates orgOut m.1.1) true ∧
      Field.Underdetermined (restrict (ΓLater orgOut) (evL true false)) (isolatesLater orgOut) ∧
      Field.Determined
        (restrict (ΓLater orgOut) (fun m => evL true false m ∧ trapOK m.1.1 = true))
        (isolatesLater orgOut) «true» := by
  have w : ((xs 2 .closes .seated .clear .charged, (2 : Drain.Depth)), (⟨true, false⟩ : Drain.Outside)) ∈
      restrict (ΓLater orgOut) (evL true false) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩,
    ⟨((xs 1 .stuck .seated .clear .charged, 0), ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨⟨((xs 2 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide⟩, ?_⟩⟩ <;>
  · rintro ⟨⟨x, d⟩, y⟩ hm; revert x d y hm; decide

end Cascade.Inspection.HiddenConditions.SealAndCheckValve
