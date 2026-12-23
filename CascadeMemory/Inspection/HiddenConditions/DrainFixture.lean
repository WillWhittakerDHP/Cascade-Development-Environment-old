import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod

/-!
# Exterior evidence about a hidden passive condition and a whole condition

`Inspection/HiddenConditions/SealAndCheckValve.lean` has a richer model of the same assembly, with two parts in series
on one route.  In `orgOut` and `orgIn` every route has one part, so `isolates` is a conjunction over the parts that lie
on a route; for a route with two parts it need not be (`Limits.series_not_conjunction`).

**The assembly.**  A fixture drain assembly separates a room from a sewer side.  It has three parts:

* the **trap**, whose retained condition is a quantity, the depth of standing water (`Depth = Fin 4`);
* the **cleanout plug**, `seated` or `loose`;
* the **vent**, `clear` or `blocked`.

Whether the sewer side carries gas on the occasion (`Sewer`: `charged`, `quiet`) is context, not a part.

**Local passage meanings.**  The trap passes sewer gas iff it holds no water (`depth = 0`); a loose plug passes gas; a
clear vent passes gas.

**Organization.**  An organization lists the routes from the sewer side to the room, each a list of parts in series.  In
`orgOut` the vent terminates outdoors, so its route does not reach the room; in `orgIn` it terminates indoors.

**The whole condition** `isolates org x`: every route to the room contains a part that does not pass gas.  It does not
depend on whether gas is present.

**The exterior side.**  `odor`: the inspector perceives sewer gas or test smoke at the fixture during this observation.
`test`: the inspector charges the sewer side with test smoke on this occasion.  The interface value `gasAtFixture`: the
sewer is charged and the assembly does not isolate.

**Admitted family** `Γ org`: every combination of part values and context, faults included, with every exterior record,
subject to two laws: the reading law (odor iff gas at the fixture) and the charge law (a test on this occasion charges
the sewer on this occasion).  The tolerance (trap depth at least 2, plug seated, vent clear) is a separate criterion and
does not restrict the family.

**Results for `orgOut`.**

* Without a test, no odor leaves the trap's seal and the whole open (`quiet_reading_open`).  With one, no odor settles
  both (`test_quiet_settles`) and leaves the trap's tolerance and the vent open (`test_quiet_parts_open`); odor settles
  that the whole fails and leaves the seal and the plug open (`test_odor_whole_settled_part_open`).
* When the charge concerns another occasion than the reading, a test with no odor leaves the whole open
  (`misaligned_test_open`).  So it does with detection that may miss gas, while a test with odor still settles failure
  (`limit_negative_open_positive_settled`).
* The whole can isolate with a part that is not closed, the vent, which lies on no route (`all_closed_rule_fails`).
  Acceptable parts isolate under `orgOut` and need not under `orgIn` (`organization_decides`).
* With the test act on the exterior side, matching fixture values glue on the untested and on the tested occasions
  (`amalg_untested`, `amalg_tested`), and no single-valued interface amalgamates the whole family
  (`no_single_valued_interface`).  The fixture values that a test with no odor permits, taken over the whole family,
  admit an assembly that does not isolate (`interface_route_overshoots`).  With the act on the hidden side the fixture
  interface amalgamates the whole family (`Limits.amalg_whole_family`).
-/

namespace Cascade.Inspection.HiddenConditions.Drain

open Cascade.Answer Cascade.Family Cascade.Assembly

/-! ## Local meanings, organization, whole condition -/

abbrev Depth := Fin 4

inductive Plug | seated | loose
  deriving DecidableEq, Repr

inductive Vent | clear | blocked
  deriving DecidableEq, Repr

inductive Sewer | charged | quiet
  deriving DecidableEq, Repr

instance : Fintype Plug := ⟨{.seated, .loose}, by intro x; cases x <;> simp⟩
instance : Fintype Vent := ⟨{.clear, .blocked}, by intro x; cases x <;> simp⟩
instance : Fintype Sewer := ⟨{.charged, .quiet}, by intro x; cases x <;> simp⟩

/-- The hidden side: the assembly's parts and the sewer-side context on this occasion. -/
structure Inside where
  depth : Depth
  plug : Plug
  vent : Vent
  sewer : Sewer
  deriving DecidableEq, Repr

def Inside.equiv : Inside ≃ Depth × Plug × Vent × Sewer where
  toFun x := (x.depth, x.plug, x.vent, x.sewer)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Inside := Fintype.ofEquiv _ Inside.equiv.symm

/-- The exterior side: the inspector's act and reading on this occasion. -/
structure Outside where
  test : Bool
  odor : Bool
  deriving DecidableEq, Repr

def Outside.equiv : Outside ≃ Bool × Bool where
  toFun y := (y.test, y.odor)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Outside := Fintype.ofEquiv _ Outside.equiv.symm

inductive Part | trap | cleanout | vent
  deriving DecidableEq, Repr

/-- Whether a part passes sewer gas. -/
def passes : Part → Inside → Bool
  | .trap, x => x.depth == 0
  | .cleanout, x => x.plug == .loose
  | .vent, x => x.vent == .clear

/-- An organization: the routes from the sewer side to the room, each a series of parts. -/
abbrev Org := List (List Part)

/-- Vent terminates outdoors: its route does not reach the room. -/
def orgOut : Drain.Org := [[.trap], [.cleanout]]
/-- Vent terminates indoors. -/
def orgIn : Drain.Org := [[.trap], [.cleanout], [.vent]]

/-- The whole condition: every room route contains a part that does not pass gas. -/
def isolates (org : Drain.Org) (x : Inside) : Bool := org.all (fun r => r.any (fun p => !passes p x))

/-- The interface value: sewer gas reaches the fixture on this occasion. -/
def gasAtFixture (org : Drain.Org) (x : Inside) : Bool := x.sewer == .charged && !isolates org x

/-- The trap holds water. -/
def trapSealed (x : Inside) : Bool := x.depth != 0

/-! ## The tolerance -/

def trapOK (x : Inside) : Bool := decide (2 ≤ x.depth.val)
def plugOK (x : Inside) : Bool := x.plug == .seated
def ventOK (x : Inside) : Bool := x.vent == .clear
def allPartsOK (x : Inside) : Bool := trapOK x && plugOK x && ventOK x

/-! ## The admitted joint family -/

/-- The two laws: reading (odor iff gas at the fixture) and charge (a test charges the sewer). -/
def lawful (org : Drain.Org) (m : Inside × Outside) : Bool :=
  (m.2.odor == gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def Γ (org : Drain.Org) : Set (Inside × Outside) := {m | lawful org m = true}

instance (org : Drain.Org) (m : Inside × Outside) : Decidable (m ∈ Γ org) :=
  inferInstanceAs (Decidable (lawful org m = true))

instance {M : Type} (D : Set M) (e : M → Prop) [∀ m, Decidable (m ∈ D)] [DecidablePred e]
    (m : M) : Decidable (m ∈ restrict D e) :=
  inferInstanceAs (Decidable (m ∈ D ∧ e m))

theorem mem_Γ {org : Drain.Org} {m : Inside × Outside} : m ∈ Γ org ↔ lawful org m = «true» := Iff.rfl

theorem mem_restrict_Γ {org : Drain.Org} {e : Inside × Outside → Prop} {m : Inside × Outside} :
    m ∈ restrict (Γ org) e ↔ lawful org m = true ∧ e m := Iff.rfl

/-- Evidence: what the exterior records on this occasion. -/
def ev (t o : Bool) (m : Inside × Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (ev t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def xs (d : Depth) (p : Plug) (v : Vent) (s : Sewer) : Inside := ⟨d, p, v, s⟩

/-! ## Admission retains faults -/

theorem every_inside_admitted (org : Drain.Org) (x : Inside) :
    ∃ y, (x, y) ∈ Γ org := ⟨⟨false, gasAtFixture org x⟩, by simp [mem_Γ, lawful]⟩

theorem faults_admitted :
    (xs 0 .loose .blocked .charged, ⟨true, true⟩) ∈ Γ orgOut ∧
      allPartsOK (xs 0 .loose .blocked .charged) = «false» := by decide

/-! ## 1. One exterior reading, different hidden answers -/

theorem quiet_reading_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (isolates orgOut ∘ Prod.fst) :=
  ⟨⟨(xs 0 .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩⟩

theorem trap_not_identified :
    ¬ ∃ f : Outside → Bool,
      f (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside)).2 =
          trapSealed (xs 0 .seated .clear .quiet) ∧
        f (xs 2 .seated .clear .quiet, (⟨false, false⟩ : Outside)).2 =
          trapSealed (xs 2 .seated .clear .quiet) :=
  Cascade.Abstraction.nonidentifiable (W := Inside × Outside) Prod.snd (trapSealed ∘ Prod.fst)
    (w₁ := (xs 0 .seated .clear .quiet, ⟨false, false⟩))
    (w₂ := (xs 2 .seated .clear .quiet, ⟨false, false⟩)) rfl (by decide)

/-! ## 2. A test on the same occasion settles the whole while parts stay open -/

theorem test_quiet_settles :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false)) (trapSealed ∘ Prod.fst) «true» := by
  refine ⟨⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩,
    ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩⟩ <;>
  · rintro ⟨x, y⟩ hm
    rw [mem_restrict_Γ] at hm
    revert x y hm; decide

theorem test_quiet_parts_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapOK ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.vent) :=
  ⟨⟨(xs 1 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .blocked .charged, ⟨true, false⟩), by decide, by decide⟩⟩

theorem test_odor_whole_settled_part_open :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.plug) := by
  refine ⟨⟨⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide,
      (xs 2 .loose .clear .charged, ⟨true, true⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide,
      (xs 0 .loose .clear .charged, ⟨true, true⟩), by decide, by decide⟩⟩
  rintro ⟨x, y⟩ hm
  rw [mem_restrict_Γ] at hm
  revert x y hm; decide

/-! ## 3. A charge on another occasion -/

/-- The laws when the test charged the sewer on an earlier occasion `a` and the reading and its interface concern
occasion `b`.  The parts persist between the occasions; the sewer context need not.  A situation is (parts and sewer at
`b`, sewer at `a`, exterior record). -/
def lawfulMis (org : Drain.Org) (m : Inside × Sewer × Outside) : Bool :=
  (m.2.2.odor == gasAtFixture org m.1) && (!m.2.2.test || m.2.1 == .charged)

def ΓMis (org : Drain.Org) : Set (Inside × Sewer × Outside) := {m | lawfulMis org m = true}

instance (org : Drain.Org) (m : Inside × Sewer × Outside) : Decidable (m ∈ ΓMis org) :=
  inferInstanceAs (Decidable (lawfulMis org m = true))

theorem misaligned_test_open :
    Field.Underdetermined
      (restrict (ΓMis orgOut) (fun m => m.2.2.test = true ∧ m.2.2.odor = false))
      (isolates orgOut ∘ Prod.fst) :=
  ⟨(xs 0 .seated .clear .quiet, .charged, ⟨true, false⟩), by decide,
    (xs 2 .seated .clear .quiet, .charged, ⟨true, false⟩), by decide, by decide⟩

/-! ## 3b. Detection that may miss gas -/

/-- The laws with the reading law weakened to soundness: a perceived odor implies gas at the fixture, but gas may reach
the fixture unperceived. -/
def lawfulLimit (org : Drain.Org) (m : Inside × Outside) : Bool :=
  (!m.2.odor || gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def ΓLimit (org : Drain.Org) : Set (Inside × Outside) := {m | lawfulLimit org m = true}

instance (org : Drain.Org) (m : Inside × Outside) : Decidable (m ∈ ΓLimit org) :=
  inferInstanceAs (Decidable (lawfulLimit org m = true))

theorem limit_negative_open_positive_settled :
    Field.Underdetermined (restrict (ΓLimit orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (ΓLimit orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst)
        «false» := by
  refine ⟨⟨(xs 0 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ hm
  revert x y hm; decide

/-! ## 4. All-parts rules -/

/-- No part passes gas. -/
def allClosed (x : Inside) : Bool := !passes .trap x && !passes .cleanout x && !passes .vent x

theorem all_closed_rule_fails :
    isolates orgOut (xs 2 .seated .clear .quiet) = true ∧
      allClosed (xs 2 .seated .clear .quiet) = false ∧
      ∀ x, allClosed x = true → isolates orgOut x = «true» := by decide

theorem organization_decides :
    (∀ x, allPartsOK x = true → isolates orgOut x = true) ∧
      allPartsOK (xs 2 .seated .clear .quiet) = true ∧
      isolates orgIn (xs 2 .seated .clear .quiet) = false ∧
      isolates orgOut (xs 1 .seated .blocked .quiet) = true ∧
      allPartsOK (xs 1 .seated .blocked .quiet) = «false» := by decide

/-! ## 5. Amalgamation over the fixture value -/

/-- The readouts on any subfamily of `Γ org`: inside, outside, and the fixture interface. -/
def fixtureS (org : Drain.Org) (Δ : Set (Inside × Outside)) (hΔ : Δ ⊆ Γ org) :
    PreSurgery Δ Inside Outside Bool where
  ins := Prod.fst
  out := Prod.snd
  ι := gasAtFixture org
  κ := Outside.odor
  compat m hm := by
    have := hΔ hm; rw [mem_Γ, lawful] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.symm

/-- The untested occasions. -/
def Γ0 (org : Drain.Org) : Set (Inside × Outside) := restrict (Γ org) (fun m => m.2.test = false)
/-- The tested occasions. -/
def Γ1 (org : Drain.Org) : Set (Inside × Outside) := restrict (Γ org) (fun m => m.2.test = true)

theorem Γ0_sub (org : Drain.Org) : Γ0 org ⊆ Γ org := fun _ h => h.1
theorem Γ1_sub (org : Drain.Org) : Γ1 org ⊆ Γ org := fun _ h => h.1

theorem amalg_untested (org : Drain.Org) : Amalg (fixtureS org (Γ0 org) (Γ0_sub org)) := by
  rintro ⟨x, y⟩ ⟨hm, -⟩ ⟨x', y'⟩ ⟨hm', ht'⟩ he
  refine ⟨(x, y'), ⟨?_, ht'⟩, rfl, rfl⟩
  simp only [fixtureS] at he ht'
  simp [mem_Γ, lawful, he, ht']

theorem amalg_tested (org : Drain.Org) : Amalg (fixtureS org (Γ1 org) (Γ1_sub org)) := by
  rintro ⟨x, y⟩ ⟨hm, ht⟩ ⟨x', y'⟩ ⟨hm', ht'⟩ he
  refine ⟨(x, y'), ⟨?_, ht'⟩, rfl, rfl⟩
  simp only [fixtureS] at he ht ht'
  rw [mem_Γ, lawful] at hm ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hm ⊢
  refine ⟨he.symm, ?_⟩
  rcases hm.2 with h | h
  · simp [ht] at h
  · exact Or.inr h

theorem untested_field (org : Drain.Org) {A : Type} (q : Inside → A) (o : Outside → Prop) :
    Field (restrict (Γ0 org) (fun m => True ∧ o m.2)) (q ∘ Prod.fst) =
      ⋃ v ∈ {v | ∃ m ∈ Γ0 org, o m.2 ∧ m.2.odor = v},
        Field (restrict (Γ0 org) (fun m => True ∧ gasAtFixture org m.1 = v)) (q ∘ Prod.fst) :=
  field_of_amalg (fixtureS org (Γ0 org) (Γ0_sub org)) (amalg_untested org) q
    (fun _ => True) o

theorem tested_field (org : Drain.Org) {A : Type} (q : Inside → A) (o : Outside → Prop) :
    Field (restrict (Γ1 org) (fun m => True ∧ o m.2)) (q ∘ Prod.fst) =
      ⋃ v ∈ {v | ∃ m ∈ Γ1 org, o m.2 ∧ m.2.odor = v},
        Field (restrict (Γ1 org) (fun m => True ∧ gasAtFixture org m.1 = v)) (q ∘ Prod.fst) :=
  field_of_amalg (fixtureS org (Γ1 org) (Γ1_sub org)) (amalg_tested org) q
    (fun _ => True) o

theorem no_single_valued_interface {I : Type}
    (S : PreSurgery (Γ orgOut) Inside Outside I) (hins : S.ins = Prod.fst)
    (hout : S.out = Prod.snd) : ¬ Amalg S := by
  intro hA
  have m1 : (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have m2 : (xs 2 .seated .clear .charged, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have m3 : (xs 2 .seated .clear .charged, (⟨true, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have c1 := S.compat _ m1
  have c2 := S.compat _ m2
  have c3 := S.compat _ m3
  rw [hins, hout] at c1 c2 c3
  have he : S.ι (S.ins (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside))) =
      S.κ (S.out (xs 2 .seated .clear .charged, (⟨true, false⟩ : Outside))) := by
    rw [hins, hout]; exact c1.trans (c2.symm.trans c3)
  obtain ⟨m, hm, e1, e2⟩ := hA _ m1 _ m3 he
  rw [hins] at e1; rw [hout] at e2
  have : m = (xs 0 .seated .clear .quiet, ⟨true, false⟩) := Prod.ext e1 e2
  subst this
  exact absurd hm (by decide)

theorem charge_law_is_K (t : Bool) (s : Sewer) :
    (!t || s == .charged) = true ↔ NonDifunctional.K t (s == .charged) := by
  cases t <;> cases s <;> simp [NonDifunctional.K]

theorem interface_route_overshoots :
    false ∈ ⋃ v ∈ {v | ∃ m ∈ Γ orgOut, ev true false m ∧ m.2.odor = v},
      Field (restrict (Γ orgOut) (fun m => True ∧ gasAtFixture orgOut m.1 = v))
        (isolates orgOut ∘ Prod.fst) := by
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨false, ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, ⟨rfl, rfl⟩, rfl⟩,
    (xs 0 .seated .clear .quiet, ⟨false, false⟩), ⟨by decide, trivial, rfl⟩, rfl⟩

end Cascade.Inspection.HiddenConditions.Drain
