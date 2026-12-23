import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod
import CascadeMemory.Inspection.HiddenConditions.DrainFixture
import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

open Cascade.Inspection.HiddenConditions.Drain (Inside Org allClosed ev gasAtFixture isolates lawful lawfulMis orgIn
  orgOut passes trapSealed xs Γ Γ1 ΓMis)
open Cascade.Inspection.HiddenConditions.Drain (Depth Outside Plug Sewer Vent)


/-!
# What the conclusions about the drain fixture rest on

Seven limits of the model in `Inspection/HiddenConditions/DrainFixture.lean`.

1. The obstruction to a single-valued interface is relative to the chosen inside/outside split: placing the inspector's
   act with the sewer-side context gives a single-valued interface that amalgamates the whole family
   (`amalg_whole_family`), and `field_of_amalg` then yields the tested verdict on the whole family
   (`whole_family_field`, `tested_quiet_via_interface`).
2. On the tested occasions the odor reading is exactly the negated whole condition (`tested_odor_is_not_isolates`).
3. Under `orgOut` and `orgIn`, `isolates` is a conjunction of part predicates (`orgOut`: trap and plug; `orgIn`: all
   three).  So "isolates iff every part closed" holds for `orgIn`, and fails for `orgOut` only because the vent lies on
   no route.
4. A series route gives a whole condition that is not a conjunction of part predicates (`series_not_conjunction`), and a
   settled whole with the closure of both participating parts open (`series_whole_settled_participant_open`).  In
   `orgOut` a test with no odor settles the closure of every route participant: the plug's
   (`orgOut_participants_settled`) and the trap's (`Drain.test_quiet_settles`).
5. With detection that is sound but may miss gas, a test with no odor does not settle the whole; one with odor settles
   its failure.
6. Under `orgOut`, a misaligned test with no odor leaves the same insides as no odor without a test
   (`misaligned_is_untested`).
7. If the trap may lose depth between the occasion of the evidence and that of the question, the test does not settle
   the later seal (`later_seal_open`); `Inspection/HiddenConditions/DrainFixture.lean` has the parts persist.
-/

namespace Cascade.Inspection.HiddenConditions.Limits

open Cascade.Answer Cascade.Family Cascade.Assembly

/-! ## 1. The obstruction is relative to the split

The inspector's act is read as a known condition of the hidden side (inside readout `(parts and context, test)`), and
the exterior readout is the odor alone. -/

/-- The split of the whole family `Γ org` with the test act on the hidden side. -/
def splitT (org : Drain.Org) : PreSurgery (Γ org) (Inside × Bool) Bool Bool where
  ins m := (m.1, m.2.test)
  out m := m.2.odor
  ι p := gasAtFixture org p.1
  κ := id
  compat m hm := by
    have := hm; change lawful org m = true at this
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.symm

theorem amalg_whole_family (org : Drain.Org) : Amalg (splitT org) := by
  rintro ⟨x, y⟩ hm ⟨x', y'⟩ _ he
  refine ⟨(x, ⟨y.test, y'.odor⟩), ?_, rfl, rfl⟩
  change gasAtFixture org x = y'.odor at he
  change lawful org (x, y) = true at hm
  change lawful org (x, ⟨y.test, y'.odor⟩) = true
  simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm ⊢
  exact ⟨he.symm, hm.2⟩

theorem whole_family_field (org : Drain.Org) {A : Type} (q : Inside × Bool → A) (o : Bool → Prop) :
    Field (restrict (Γ org) (fun m => (m.2.test = true) ∧ o m.2.odor)) (q ∘ (splitT org).ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ org, o m.2.odor ∧ m.2.odor = v},
        Field (restrict (Γ org) (fun m => m.2.test = true ∧ gasAtFixture org m.1 = v))
          (q ∘ (splitT org).ins) :=
  field_of_amalg (splitT org) (amalg_whole_family org) q (fun p => p.2 = true) o

theorem tested_quiet_via_interface :
    Field.Determined
      (restrict (Γ orgOut) (fun m => m.2.test = true ∧ gasAtFixture orgOut m.1 = false))
      (isolates orgOut ∘ Prod.fst) «true» := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hm, ht, hg⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## 2. On the tested occasions the readout restates the whole condition -/

theorem tested_odor_is_not_isolates :
    ∀ m : Inside × Outside, m ∈ Γ1 orgOut → m.2.odor = !isolates orgOut m.1 := by
  rintro ⟨x, y⟩ ⟨hm, ht⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## 3. `isolates` as a conjunction of part predicates -/

theorem isolates_orgOut_conj :
    ∀ x, isolates orgOut x = (!passes .trap x && !passes .cleanout x) := by decide

theorem isolates_orgIn_eq_allClosed : ∀ x, isolates orgIn x = allClosed x := by decide

/-! ## 4. A series route: a whole condition that is no conjunction of part predicates -/

/-- One route from the sewer to the room, through trap and cleanout in series. -/
def orgSeries : Drain.Org := [[.trap, .cleanout]]

theorem isolates_series : ∀ x, isolates orgSeries x = (trapSealed x || x.plug == .seated) := by
  decide

theorem series_not_conjunction :
    ¬ ∃ (f : Depth → Bool) (g : Plug → Bool) (h : Vent → Bool) (k : Sewer → Bool),
        ∀ x, isolates orgSeries x = (f x.depth && g x.plug && h x.vent && k x.sewer) := by
  rintro ⟨f, g, h, k, H⟩
  have h1 := H (xs 0 .seated .clear .quiet)
  have h2 := H (xs 2 .loose .clear .quiet)
  have h3 := H (xs 0 .loose .clear .quiet)
  have e1 : isolates orgSeries (xs 0 .seated .clear .quiet) = «true» := by decide
  have e2 : isolates orgSeries (xs 2 .loose .clear .quiet) = «true» := by decide
  have e3 : isolates orgSeries (xs 0 .loose .clear .quiet) = «false» := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have a1 : f 0 = true ∧ h .clear = true ∧ k .quiet = «true» := by
    have := h1.symm; simp only [xs, Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.2, this.2⟩
  have a2 : g .loose = «true» := by
    have := h2.symm; simp only [xs, Bool.and_eq_true] at this
    exact this.1.1.2
  have := h3.symm
  simp only [xs, a1.1, a1.2.1, a1.2.2, a2] at this
  exact Bool.noConfusion this

theorem series_whole_settled_participant_open :
    Field.Determined (restrict (Γ orgSeries) (ev true false)) (isolates orgSeries ∘ Prod.fst) true ∧
      Field.Underdetermined (restrict (Γ orgSeries) (ev true false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgSeries) (ev true false)) (fun m => m.1.plug) := by
  refine ⟨⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .loose .clear .charged, ⟨true, false⟩), by decide, by decide⟩⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change lawful orgSeries (x, y) = true at hm
  revert x y; decide

theorem orgOut_participants_settled :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.plug) .seated := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## 5. Detection that may miss gas -/

/-- With the reading law weakened to soundness (`Drain.lawfulLimit`), a test with no odor does not settle isolation,
while a test with odor still settles its failure. -/
example :
    Field.Underdetermined (restrict (Drain.ΓLimit orgOut) (ev true false))
        (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (Drain.ΓLimit orgOut) (ev true true))
        (isolates orgOut ∘ Prod.fst) «false» := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 0 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change Drain.lawfulLimit orgOut (x, y) = true at hm
  revert x y; decide

/-! ## 6. A misaligned test with no odor leaves the same insides as no odor without a test -/

theorem misaligned_is_untested :
    ∀ x : Inside, (∃ s : Sewer, (x, s, (⟨true, false⟩ : Outside)) ∈ ΓMis orgOut) ↔
      (x, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by
  intro x
  constructor
  · rintro ⟨s, hs⟩
    change lawfulMis orgOut _ = true at hs
    change lawful orgOut _ = true
    revert hs; cases s <;> revert x <;> decide
  · intro h
    refine ⟨.charged, ?_⟩
    change lawful orgOut _ = true at h
    change lawfulMis orgOut _ = true
    revert h; revert x; decide

/-! ## 7. Evidence occasion versus question occasion

Test and reading are aligned on occasion `a`; the question concerns the trap at a later occasion `b`, and the depth may
only fall between them. -/

def lawfulB (m : Inside × Depth × Outside) : Bool :=
  lawful orgOut (m.1, m.2.2) && decide (m.2.1 ≤ m.1.depth)

def ΓB : Set (Inside × Depth × Outside) := {m | lawfulB m = true}

instance (m : Inside × Depth × Outside) : Decidable (m ∈ ΓB) :=
  inferInstanceAs (Decidable (lawfulB m = true))

theorem later_seal_open :
    Field.Underdetermined
      (restrict ΓB (fun m => m.2.2.test = true ∧ m.2.2.odor = false))
      (fun m => m.2.1 != 0) :=
  ⟨(xs 2 .seated .clear .charged, 0, ⟨true, false⟩), by decide,
    (xs 2 .seated .clear .charged, 2, ⟨true, false⟩), by decide, by decide⟩

end Cascade.Inspection.HiddenConditions.Limits
