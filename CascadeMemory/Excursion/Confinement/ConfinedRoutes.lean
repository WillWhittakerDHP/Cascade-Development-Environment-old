import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Routes confined to a region: what one excursion decides

`R : X → X → Prop` is a step relation and `U` a region.  A route from `U` may leave `U`, travel outside
and come back.  When may the question "does `a` reach `b`?" be answered inside `U`?

* `reach_iff_confined_iff`: for ends in `U`, unrestricted and confined reach agree **iff every single
  excursion** (a step from `U` followed by steps taken outside `U`) that returns to `U` can be replaced
  by a route inside `U`.  Nothing need be checked about routes with several excursions.
* `reach_iff_confined_all_iff`: for ends anywhere, they agree iff `U` has no exit.
* `noExit_image_least`: the least region with no exit that contains `U` is what `U` reaches.
* `fixed_context_iff`: the same criterion for steps that move a bearer and a context together.  Moving
  the bearer in the fixed context `c` gives all changes of bearer reachable from `c`, whatever context
  they end in, iff each single excursion out of `c` is matched, on the bearer, by moves in `c`.
* `Examples.LateExit.no_radius_criterion`: no test that sees only the steps within a fixed distance of
  the context decides this.  The excursion condition cannot be replaced by one of bounded radius.

`Cascade.Excursion.steps_iff_summary` counts lengths and treats the outside as a given relation between
entrances and exits; it says how to compute with excursions.  The question here is when they may be
ignored.
-/

namespace Cascade.Excursion.Confinement

open Relation

variable {X C : Type*} {U : Set X} {R : X → X → Prop}

/-- A step with both ends in the region. -/
def Within (U : Set X) (R : X → X → Prop) (a b : X) : Prop := a ∈ U ∧ b ∈ U ∧ R a b

/-- No step leaves the region. -/
def NoExit (U : Set X) (R : X → X → Prop) : Prop := ∀ a b, a ∈ U → R a b → b ∈ U

/-- **One excursion**: a step from `a`, then steps each of which starts outside `U`.  It may end in `U` or
still be outside. -/
def Exc (U : Set X) (R : X → X → Prop) (a b : X) : Prop :=
  ∃ z, R a z ∧ ReflTransGen (fun x y => x ∉ U ∧ R x y) z b

theorem Exc.reach {a b : X} (h : Exc U R a b) : ReflTransGen R a b :=
  let ⟨_, h1, h2⟩ := h; .head h1 (ReflTransGen.mono (fun _ _ h => h.2) _ _ h2)

theorem confined_reach {a b : X} (h : ReflTransGen (Within U R) a b) : ReflTransGen R a b :=
  ReflTransGen.mono (fun _ _ h => h.2.2) _ _ h

theorem confined_mem {a b : X} (ha : a ∈ U) (h : ReflTransGen (Within U R) a b) : b ∈ U := by
  cases h with
  | refl => exact ha
  | tail _ h => exact h.2.1

/-- **Every route from the region is a chain of returning excursions, then at most one that has not
returned.** -/
theorem reach_decompose {a q : X} (ha : a ∈ U) (h : ReflTransGen R a q) :
    ∃ w ∈ U, ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ Exc U R x y) a w ∧ (q = w ∨ Exc U R w q) := by
  induction h with
  | refl => exact ⟨a, ha, .refl, .inl rfl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨w, hw, haw, h⟩ := ih
    by_cases hp : p ∈ U
    · refine ⟨p, hp, ?_, .inr ⟨q, hpq, .refl⟩⟩
      rcases h with rfl | h
      · exact haw
      · exact haw.tail ⟨hw, hp, h⟩
    · rcases h with rfl | ⟨z, h1, h2⟩
      · exact absurd hw hp
      · exact ⟨w, hw, haw, .inr ⟨z, h1, h2.tail ⟨hp, hpq⟩⟩⟩

/-- **Reach between points of a region is reach inside it iff every single returning excursion has a
replacement inside.** -/
theorem reach_iff_confined_iff :
    (∀ a ∈ U, ∀ b ∈ U, (ReflTransGen R a b ↔ ReflTransGen (Within U R) a b)) ↔
      ∀ a ∈ U, ∀ b ∈ U, Exc U R a b → ReflTransGen (Within U R) a b := by
  refine ⟨fun h a ha b hb e => (h a ha b hb).1 e.reach, fun h a ha b hb => ⟨fun r => ?_, confined_reach⟩⟩
  obtain ⟨w, hw, haw, hq⟩ := reach_decompose ha r
  have key : ReflTransGen (Within U R) a w := by
    clear hq
    induction haw with
    | refl => exact .refl
    | tail _ hs ih => exact (ih hs.1).trans (h _ hs.1 _ hs.2.1 hs.2.2)
  rcases hq with rfl | e
  · exact key
  · exact key.trans (h _ hw _ hb e)

/-- **For targets anywhere, confinement is harmless iff the region has no exit.** -/
theorem reach_iff_confined_all_iff :
    (∀ a ∈ U, ∀ b, (ReflTransGen R a b ↔ ReflTransGen (Within U R) a b)) ↔ NoExit U R := by
  refine ⟨fun h a b ha hab => confined_mem ha ((h a ha b).1 (.single hab)), fun h a ha b =>
    ⟨fun r => ?_, confined_reach⟩⟩
  induction r with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨confined_mem ha ih, h _ _ (confined_mem ha ih) hs, hs⟩

/-- What a region reaches is the least region without exit that contains it. -/
theorem noExit_image_least :
    U ⊆ {b | ∃ a ∈ U, ReflTransGen R a b} ∧ NoExit {b | ∃ a ∈ U, ReflTransGen R a b} R ∧
      ∀ W : Set X, U ⊆ W → NoExit W R → {b | ∃ a ∈ U, ReflTransGen R a b} ⊆ W := by
  refine ⟨fun a ha => ⟨a, ha, .refl⟩, fun a b ⟨c, hc, h⟩ hab => ⟨c, hc, h.tail hab⟩, ?_⟩
  rintro W hUW hW b ⟨a, ha, h⟩
  induction h with
  | refl => exact hUW ha
  | tail _ hs ih => exact hW _ _ ih hs

/-! ## A fixed context -/

/-- Moving the bearer while the context stays `c`. -/
def InContext (S : X × C → X × C → Prop) (c : C) (x y : X) : Prop := S (x, c) (y, c)

/-- The change of bearer from `x` to `y` is reachable from context `c`, whatever the final context. -/
def Reachable (S : X × C → X × C → Prop) (c : C) (x y : X) : Prop :=
  ∃ c', ReflTransGen S (x, c) (y, c')

/-- **Fixing the context loses no change of bearer iff no single excursion out of the context gains one.**
The excursion may end in `c` or in another context. -/
theorem fixed_context_iff (S : X × C → X × C → Prop) (c : C) :
    (∀ x y, Reachable S c x y ↔ ReflTransGen (InContext S c) x y) ↔
      ∀ x q, Exc {p | p.2 = c} S (x, c) q → ReflTransGen (InContext S c) x q.1 := by
  constructor
  · intro h x q e
    exact (h x q.1).1 ⟨q.2, e.reach⟩
  intro h x y
  refine ⟨fun ⟨c', r⟩ => ?_, fun r => ⟨c, r.lift (fun x => (x, c)) fun _ _ h => h⟩⟩
  obtain ⟨w, hw, haw, hq⟩ := reach_decompose (U := {p : X × C | p.2 = c}) (a := (x, c)) rfl r
  have key : ReflTransGen (InContext S c) x w.1 := by
    clear hq
    induction haw with
    | refl => exact .refl
    | @tail p q _ hs ih =>
      obtain ⟨px, pc⟩ := p
      obtain ⟨hp, -, e⟩ := hs
      obtain rfl : pc = c := hp
      exact (ih rfl).trans (h px q e)
  obtain ⟨wx, wc⟩ := w
  obtain rfl : wc = c := hw
  rcases hq with hq | e
  · obtain rfl : y = wx := congrArg Prod.fst hq
    exact key
  · exact key.trans (h wx _ e)

/-! ## No criterion of bounded radius -/

namespace Examples.LateExit

/-- Contexts `0, 1, 2, …` are passed one after the other with the bearer unchanged; only the step into
context `n + 1` may change it, and only if `e` allows. -/
def S (n : ℕ) (e : Prop) (p q : Bool × ℕ) : Prop :=
  q.2 = p.2 + 1 ∧ (q.1 = p.1 ∨ (e ∧ p.2 = n))

/-- The two systems have the same steps from every context before `n`. -/
theorem same_steps {n : ℕ} {e e' : Prop} {p q : Bool × ℕ} (h : p.2 < n) : S n e p q ↔ S n e' p q := by
  have : p.2 ≠ n := h.ne
  simp [S, this]

/-- In context `0` alone the bearer never changes. -/
theorem inContext_false {n : ℕ} {e : Prop} (x y : Bool) : ¬ InContext (S n e) 0 x y :=
  fun h => absurd h.1 (by simp)

/-- Without the late step the fixed context loses nothing. -/
theorem fixed (n : ℕ) : ∀ x y, Reachable (S n False) 0 x y ↔ ReflTransGen (InContext (S n False) 0) x y := by
  refine fun x y => ⟨fun ⟨c', h⟩ => ?_, fun r => ⟨0, r.lift (fun x => (x, 0)) fun _ _ h => h⟩⟩
  have : ∀ q : Bool × ℕ, ReflTransGen (S n False) (x, 0) q → q.1 = x := by
    intro q h
    induction h with
    | refl => rfl
    | tail _ h ih => rcases h.2 with h | h
                     · exact h.trans ih
                     · exact h.1.elim
  obtain rfl : y = x := this _ h
  exact .refl

/-- With it, a change of bearer is reachable that the fixed context does not have. -/
theorem not_fixed (n : ℕ) :
    ¬ ∀ x y, Reachable (S n True) 0 x y ↔ ReflTransGen (InContext (S n True) 0) x y := by
  intro h
  have go : ∀ k, ReflTransGen (S n True) (false, 0) (false, k) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail ⟨rfl, .inl rfl⟩
  have := (h false true).1 ⟨n + 1, (go n).tail ⟨rfl, .inr ⟨trivial, rfl⟩⟩⟩
  rcases this.cases_head with h | ⟨_, h, _⟩
  · exact Bool.noConfusion h
  · exact inContext_false _ _ h

/-- **No criterion of bounded radius.**  A test `K` that gives the same result on two systems with the same
steps from every context before `n` is not the condition that context `0` loses nothing. -/
theorem no_radius_criterion (n : ℕ) (K : (Bool × ℕ → Bool × ℕ → Prop) → Prop)
    (hK : ∀ T T' : Bool × ℕ → Bool × ℕ → Prop, (∀ p q, p.2 < n → (T p q ↔ T' p q)) → (K T ↔ K T')) :
    ¬ ∀ T, K T ↔ ∀ x y, Reachable T 0 x y ↔ ReflTransGen (InContext T 0) x y := fun h =>
  not_fixed n ((h _).1 ((hK _ _ fun _ _ hp => same_steps hp).1 ((h _).2 (fixed n))))

end Examples.LateExit

end Cascade.Excursion.Confinement
