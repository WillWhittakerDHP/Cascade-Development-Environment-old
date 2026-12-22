import Mathlib.Logic.Relation
import Mathlib.Order.Directed
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Chain

/-!
# When reach through pooled steps is reach through one member

`R c` is the step relation of member `c` of a family: a context, a condition, a possible organization.
Pooling forgets which member each step came from.  A pooled route may then use steps of several members,
though no single member has the route.

* `pooled_exact_iff`: pooled reach is reach in some single member **iff** the relation "reachable in some
  member" is transitive.  A nonempty family is assumed; `pooled_exact_iff'` gives the general case, in
  which reflexivity is the extra condition.
* `pooled_exact_of_closure_directed`: it suffices that any two members' reach relations lie in that of a
  third.  `Examples.Splice.not_exact` has two members and one step each; `Examples.reach_exact_not_directed`
  shows that directedness is not necessary.
* `chain_in_one_of_directed`: if the steps themselves are directed, every finite pooled route is a route of
  one member, step for step.  `Cascade.Excursion.union_exact_of_top` is the case of a greatest member,
  stated for excursions with lengths.
* `Examples.Splice.exactness_not_monotone`: exactness can be lost and regained as members are added.
-/

namespace Cascade.Excursion.Pooling

open Relation

section General
variable {X C : Type*} (R : C → X → X → Prop)

/-- Steps of any member. -/
def PooledStep (x y : X) : Prop := ∃ c, R c x y

/-- Reachable within some single member. -/
def ReachInOne (x y : X) : Prop := ∃ c, ReflTransGen (R c) x y

variable {R}

theorem ReachInOne.pooled {x y : X} (h : ReachInOne R x y) : ReflTransGen (PooledStep R) x y :=
  let ⟨c, h⟩ := h; ReflTransGen.mono (fun _ _ h => ⟨c, h⟩) _ _ h

/-- **Pooled reach is reach in one member iff reach in one member is reflexive and transitive.** -/
theorem pooled_exact_iff' :
    (∀ x y, ReflTransGen (PooledStep R) x y ↔ ReachInOne R x y) ↔
      (∀ x, ReachInOne R x x) ∧ ∀ x y z, ReachInOne R x y → ReachInOne R y z → ReachInOne R x z := by
  constructor
  · intro h
    exact ⟨fun x => (h x x).1 .refl, fun x y z h1 h2 => (h x z).1 (h1.pooled.trans h2.pooled)⟩
  · rintro ⟨hr, ht⟩ x y
    refine ⟨fun h => ?_, ReachInOne.pooled⟩
    induction h with
    | refl => exact hr x
    | tail _ hs ih => exact let ⟨c, hs⟩ := hs; ht _ _ _ ih ⟨c, .single hs⟩

/-- **For a nonempty family transitivity alone decides.** -/
theorem pooled_exact_iff [Nonempty C] :
    (∀ x y, ReflTransGen (PooledStep R) x y ↔ ReachInOne R x y) ↔
      ∀ x y z, ReachInOne R x y → ReachInOne R y z → ReachInOne R x z :=
  pooled_exact_iff'.trans ⟨And.right, fun h => ⟨fun _ => ⟨Classical.arbitrary C, .refl⟩, h⟩⟩

/-- It suffices that any two members' reach relations are contained in that of a third. -/
theorem pooled_exact_of_closure_directed [Nonempty C]
    (h : Directed (· ≤ ·) fun c => ReflTransGen (R c)) (x y : X) :
    ReflTransGen (PooledStep R) x y ↔ ReachInOne R x y :=
  pooled_exact_iff.2 (fun x y z ⟨c, h1⟩ ⟨d, h2⟩ =>
    let ⟨e, hc, hd⟩ := h c d; ⟨e, (hc x y h1).trans (hd y z h2)⟩) x y

/-- **If the members' steps are directed, every finite pooled route is a route of one member.** -/
theorem chain_in_one_of_directed [Nonempty C] (h : Directed (· ≤ ·) R) :
    ∀ l : List X, l.IsChain (PooledStep R) → ∃ c, l.IsChain (R c)
  | [], _ => ⟨Classical.arbitrary C, .nil⟩
  | [_], _ => ⟨Classical.arbitrary C, .singleton _⟩
  | x :: y :: t, hl => by
    obtain ⟨⟨c, hc⟩, ht⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨d, hd⟩ := chain_in_one_of_directed h (y :: t) ht
    obtain ⟨e, hce, hde⟩ := h c d
    exact ⟨e, List.isChain_cons_cons.2 ⟨hce _ _ hc, hd.imp fun _ _ => hde _ _⟩⟩

end General

namespace Examples

/-- A one-step relation. -/
def step (a b : Fin 3) (x y : Fin 3) : Prop := x = a ∧ y = b

theorem reach_step {a b x y : Fin 3} (hab : a ≠ b) :
    ReflTransGen (step a b) x y ↔ x = y ∨ (x = a ∧ y = b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      obtain ⟨rfl, rfl⟩ := h
      rcases ih with rfl | ⟨-, h⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd h hab
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .refl
    · exact .single ⟨rfl, rfl⟩

namespace Splice

/-- One member has only the step `0 → 1`, the other only `1 → 2`. -/
def two : Bool → Fin 3 → Fin 3 → Prop
  | false => step 0 1
  | true => step 1 2

/-- The first member alone, then both, then both with a member that has the two steps. -/
def three : Option Bool → Fin 3 → Fin 3 → Prop
  | some b => two b
  | none => PooledStep two

/-- The pooled route `0 → 1 → 2` belongs to neither member. -/
theorem not_exact : ¬ ∀ x y, ReflTransGen (PooledStep two) x y ↔ ReachInOne two x y := by
  intro h
  obtain ⟨c, hc⟩ := (h 0 2).1
    ((ReflTransGen.single ⟨false, rfl, rfl⟩).tail (⟨true, rfl, rfl⟩ : PooledStep two 1 2))
  cases c
  · exact absurd ((reach_step (by decide)).1 hc) (by decide)
  · exact absurd ((reach_step (by decide)).1 hc) (by decide)

/-- **Exactness is not monotone in the family**: one member is exact, a second destroys it, a third
restores it. -/
theorem exactness_not_monotone :
    (∀ x y, ReflTransGen (PooledStep fun _ : Unit => two false) x y ↔
        ReachInOne (fun _ : Unit => two false) x y) ∧
      (¬ ∀ x y, ReflTransGen (PooledStep two) x y ↔ ReachInOne two x y) ∧
      ∀ x y, ReflTransGen (PooledStep three) x y ↔ ReachInOne three x y := by
  refine ⟨pooled_exact_of_closure_directed fun _ _ => ⟨(), le_rfl, le_rfl⟩, not_exact, ?_⟩
  have le (c : Option Bool) : ReflTransGen (three c) ≤ ReflTransGen (three none) := by
    intro x y h
    cases c with
    | none => exact h
    | some b => exact ReflTransGen.mono (fun _ _ h => ⟨b, h⟩) _ _ h
  exact pooled_exact_of_closure_directed fun c d => ⟨none, le c, le d⟩

end Splice

/-- Two members with steps that never meet: exact, though neither lies in the other. -/
def apart : Bool → Fin 3 → Fin 3 → Prop
  | false => step 0 1
  | true => step 0 2

/-- **Directedness of the reach relations is not necessary.** -/
theorem reach_exact_not_directed :
    (∀ x y, ReflTransGen (PooledStep apart) x y ↔ ReachInOne apart x y) ∧
      ¬ Directed (· ≤ ·) fun c => ReflTransGen (apart c) := by
  have key {x y : Fin 3} : ReachInOne apart x y ↔ x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2)) := by
    constructor
    · rintro ⟨c, h⟩
      cases c
      · rcases (reach_step (by decide)).1 h with h | h <;> tauto
      · rcases (reach_step (by decide)).1 h with h | h <;> tauto
    · rintro (rfl | ⟨rfl, rfl | rfl⟩)
      · exact ⟨false, .refl⟩
      · exact ⟨false, .single ⟨rfl, rfl⟩⟩
      · exact ⟨true, .single ⟨rfl, rfl⟩⟩
  constructor
  · refine pooled_exact_iff.2 fun x y z h1 h2 => ?_
    rw [key] at *
    revert x y z; decide
  · intro h
    obtain ⟨e, h1, h2⟩ := h false true
    have a := h1 0 1 (.single ⟨rfl, rfl⟩)
    have b := h2 0 2 (.single ⟨rfl, rfl⟩)
    cases e
    · exact absurd ((reach_step (by decide)).1 b) (by decide)
    · exact absurd ((reach_step (by decide)).1 a) (by decide)

end Examples

end Cascade.Excursion.Pooling
