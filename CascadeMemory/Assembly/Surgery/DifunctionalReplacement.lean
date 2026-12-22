import Cascade.Assembly
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Replacing a middle relation by agreement of readouts, with the ends fixed

A whole is observed only at its ends: `R : A → X → Prop` and `S : Y → B → Prop` attach the ends to a middle
relation `K : X → Y → Prop`, and what is seen is `Seen R K S a b`, that some `x`, `y` have `R a x`, `K x y`,
`S y b`.  `Cascade.Assembly.eqRep_iff_difunctional` says when `K` itself is agreement of two readouts.  Here
`K` may be exchanged for any middle with the same view from the ends.

* `seen_le_iff`: a middle `D` shows nothing beyond `K` iff it lies below the **saturation** of `K`, the
  largest middle with that property.
* `containing_iff`: some difunctional middle containing `K` has the same view iff the difunctional closure
  of `K` lies below the saturation.
* `replaceable_iff`: some difunctional middle has the same view iff some `E` below the saturation covers the
  view and has its difunctional closure below the saturation.
* `not_replaceable_of_singledOut`: four ends that each single out one middle point carry any failure of
  difunctionality to the outside.
* `middle_recoverable_iff`: the view determines the middle iff every pair of middle points is singled out.
* `comp_of_atMostTwo`: two difunctional relations compose to a difunctional one when at most two values lie
  between them; `Examples.ThreeBetween.comp_not_difunctional` shows that three can fail.
-/

namespace Cascade.Assembly.Surgery.DifunctionalReplacement

open Cascade.Assembly

section General
variable {A X Y B : Type}

/-- What the ends see of a middle relation. -/
def Seen (R : A → X → Prop) (K : X → Y → Prop) (S : Y → B → Prop) (a : A) (b : B) : Prop :=
  ∃ x y, R a x ∧ K x y ∧ S y b

/-- The pairs that may be added to the middle without showing anything new at the ends. -/
def saturation (R : A → X → Prop) (K : X → Y → Prop) (S : Y → B → Prop) (x : X) (y : Y) : Prop :=
  ∀ a b, R a x → S y b → Seen R K S a b

/-- The least difunctional relation containing `K`. -/
inductive Closure (K : X → Y → Prop) : X → Y → Prop
  | base {x y} : K x y → Closure K x y
  | step {x x' y y'} : Closure K x y → Closure K x' y → Closure K x' y' → Closure K x y'

variable {R : A → X → Prop} {K D : X → Y → Prop} {S : Y → B → Prop}

theorem closure_difunctional (K : X → Y → Prop) : Difunctional (Closure K) :=
  fun _ _ _ _ => .step

theorem closure_least (hD : Difunctional D) (h : ∀ x y, K x y → D x y) {x : X} {y : Y}
    (hc : Closure K x y) : D x y := by
  induction hc with
  | base hk => exact h _ _ hk
  | step _ _ _ i1 i2 i3 => exact hD _ _ _ _ i1 i2 i3

/-- **The saturation is the largest middle that shows nothing new.** -/
theorem seen_le_iff :
    (∀ a b, Seen R D S a b → Seen R K S a b) ↔ ∀ x y, D x y → saturation R K S x y :=
  ⟨fun h x y hD a b ha hb => h a b ⟨x, y, ha, hD, hb⟩,
   fun h a b ⟨x, y, ha, hD, hb⟩ => h x y hD a b ha hb⟩

/-- **A difunctional middle containing `K` with the same view exists iff the closure of `K` lies below the
saturation.** -/
theorem containing_iff :
    (∃ D, Difunctional D ∧ (∀ x y, K x y → D x y) ∧ ∀ a b, Seen R D S a b ↔ Seen R K S a b) ↔
      ∀ x y, Closure K x y → saturation R K S x y := by
  constructor
  · rintro ⟨D, hD, hK, h⟩ x y hc
    exact seen_le_iff.1 (fun a b => (h a b).1) x y (closure_least hD hK hc)
  · intro h
    exact ⟨Closure K, closure_difunctional K, fun _ _ => .base, fun a b =>
      ⟨seen_le_iff.2 h a b, fun ⟨x, y, ha, hk, hb⟩ => ⟨x, y, ha, .base hk, hb⟩⟩⟩

/-- **A difunctional middle with the same view exists iff some relation covers the view and keeps its
difunctional closure below the saturation.**  The replacement need not contain `K`. -/
theorem replaceable_iff :
    (∃ D, Difunctional D ∧ ∀ a b, Seen R D S a b ↔ Seen R K S a b) ↔
      ∃ E : X → Y → Prop, (∀ a b, Seen R K S a b → Seen R E S a b) ∧
        ∀ x y, Closure E x y → saturation R K S x y := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact ⟨D, fun a b => (h a b).2, fun x y hc =>
      seen_le_iff.1 (fun a b => (h a b).1) x y (closure_least hD (fun _ _ h => h) hc)⟩
  · rintro ⟨E, hcov, h⟩
    refine ⟨Closure E, closure_difunctional E, fun a b => ⟨seen_le_iff.2 h a b, fun hs => ?_⟩⟩
    obtain ⟨x, y, ha, hk, hb⟩ := hcov a b hs
    exact ⟨x, y, ha, .base hk, hb⟩

/-! ## Ends that single out a middle point -/

/-- `a` is attached to `x` and to nothing else. -/
def SinglesOut (R : A → X → Prop) (a : A) (x : X) : Prop := ∀ x', R a x' ↔ x' = x

theorem seen_iff_of_singlesOut {a : A} {b : B} {x : X} {y : Y} (ha : SinglesOut R a x)
    (hb : SinglesOut (fun b y => S y b) b y) (K : X → Y → Prop) : Seen R K S a b ↔ K x y := by
  constructor
  · rintro ⟨x', y', h1, h2, h3⟩
    obtain rfl := (ha x').1 h1
    obtain rfl := (hb y').1 h3
    exact h2
  · exact fun h => ⟨x, y, (ha x).2 rfl, h, (hb y).2 rfl⟩

/-- **A failure of difunctionality between points that the ends single out cannot be repaired.** -/
theorem not_replaceable_of_singledOut {x x' : X} {y y' : Y} {a a' : A} {b b' : B}
    (ha : SinglesOut R a x) (ha' : SinglesOut R a' x')
    (hb : SinglesOut (fun b y => S y b) b y) (hb' : SinglesOut (fun b y => S y b) b' y')
    (h1 : K x y) (h2 : K x' y) (h3 : K x' y') (h4 : ¬ K x y') :
    ¬ ∃ D, Difunctional D ∧ ∀ a b, Seen R D S a b ↔ Seen R K S a b := by
  rintro ⟨D, hD, h⟩
  have t {a : A} {b : B} {x : X} {y : Y} (ha : SinglesOut R a x)
      (hb : SinglesOut (fun b y => S y b) b y) : D x y ↔ K x y :=
    (seen_iff_of_singlesOut ha hb D).symm.trans ((h a b).trans (seen_iff_of_singlesOut ha hb K))
  exact h4 ((t ha hb').1 (hD _ _ _ _ ((t ha hb).2 h1) ((t ha' hb).2 h2) ((t ha' hb').2 h3)))

/-- **The view determines the middle iff every pair of middle points is singled out by some pair of
ends.** -/
theorem middle_recoverable_iff :
    (∀ K K' : X → Y → Prop, (∀ a b, Seen R K S a b ↔ Seen R K' S a b) → ∀ x y, K x y ↔ K' x y) ↔
      ∀ x y, ∃ a b, SinglesOut R a x ∧ SinglesOut (fun b y => S y b) b y := by
  constructor
  · intro h x y
    by_contra hno
    -- removing the pair `(x, y)` from the full relation is then invisible
    have := (h (fun _ _ => True) (fun x' y' => ¬ (x' = x ∧ y' = y)) (fun a b => ?_) x y).1 trivial
    · exact this ⟨rfl, rfl⟩
    refine ⟨fun ⟨x', y', h1, _, h3⟩ => ?_, fun ⟨x', y', h1, _, h3⟩ => ⟨x', y', h1, trivial, h3⟩⟩
    by_contra hs
    have all : ∀ x' y', R a x' → S y' b → x' = x ∧ y' = y := fun u v hu hv =>
      by_contra fun hn => hs ⟨u, v, hu, hn, hv⟩
    obtain ⟨rfl, rfl⟩ := all x' y' h1 h3
    exact hno ⟨a, b, fun u => ⟨fun hu => (all u y' hu h3).1, fun e => e ▸ h1⟩,
      fun v => ⟨fun hv => (all x' v h1 hv).2, fun e => e ▸ h3⟩⟩
  · intro h K K' hs x y
    obtain ⟨a, b, ha, hb⟩ := h x y
    exact (seen_iff_of_singlesOut ha hb K).symm.trans
      ((hs a b).trans (seen_iff_of_singlesOut ha hb K'))

/-! ## Composition -/

/-- **With at most two values between them, difunctional relations compose to a difunctional one.** -/
theorem comp_of_atMostTwo {K : A → X → Prop} {L : X → B → Prop}
    (h2 : ∀ x y z : X, x = y ∨ y = z ∨ x = z) (hK : Difunctional K) (hL : Difunctional L) :
    Difunctional (Relation.Comp K L) := by
  rintro a a' b b' ⟨x, k1, l1⟩ ⟨y, k2, l2⟩ ⟨z, k3, l3⟩
  rcases h2 x y z with rfl | rfl | rfl
  · exact ⟨z, hK _ _ _ _ k1 k2 k3, l3⟩
  · exact ⟨x, k1, hL _ _ _ _ l1 l2 l3⟩
  · exact ⟨x, k1, l3⟩

end General

namespace Examples.ThreeBetween

/-- `false` reads `0`; `true` reads `1` or `2`. -/
def K (a : Bool) (x : Fin 3) : Prop := a = decide (x ≠ 0)

/-- `0` and `1` give `false`; `2` gives `true`. -/
def L (x : Fin 3) (b : Bool) : Prop := decide (x = 2) = b

/-- **Three values between suffice for failure**: both relations are agreement of readouts, their composite
is not difunctional. -/
theorem comp_not_difunctional :
    Difunctional K ∧ Difunctional L ∧ ¬ Difunctional (Relation.Comp K L) := by
  refine ⟨fun _ _ _ _ h1 h2 h3 => h1.trans (h2.symm.trans h3),
    fun _ _ _ _ h1 h2 h3 => ?_, fun h => ?_⟩
  · exact h1.trans (h2.symm.trans h3)
  · obtain ⟨x, h1, h2⟩ := h false true false true ⟨0, by simp [K], by simp [L]⟩
      ⟨1, by simp [K], by simp [L]⟩ ⟨2, by simp [K], by simp [L]⟩
    simp only [K, L] at h1 h2
    revert h1 h2
    fin_cases x <;> simp

end Examples.ThreeBetween

end Cascade.Assembly.Surgery.DifunctionalReplacement
