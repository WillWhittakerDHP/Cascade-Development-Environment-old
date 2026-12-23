import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Routes confined to a region

`R : X → X → Prop` is a step relation and `U` a region.  `Within U R` keeps the steps with both ends in `U`;
`Exc U R` is one excursion.  The last section moves a bearer and a context together and fixes the context.

`Cascade.Excursion.steps_iff_summary` computes lengths with excursions given as a relation between entrances and
exits.  Here the question is when excursions may be ignored.
-/

namespace Cascade.Excursion.Confinement

open Relation

variable {X C : Type*} {U : Set X} {R : X → X → Prop}

/-- A step with both ends in the region. -/
def Within (U : Set X) (R : X → X → Prop) (a b : X) : Prop := a ∈ U ∧ b ∈ U ∧ R a b

/-- No step leaves the region. -/
def NoExit (U : Set X) (R : X → X → Prop) : Prop := ∀ a b, a ∈ U → R a b → b ∈ U

/-- One excursion: a step from `a`, then steps each of which starts outside `U`.  It may end in `U` or be still
outside.  A single step that stays in `U` counts. -/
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

theorem reach_decompose {a q : X} (ha : a ∈ U) (h : ReflTransGen R a q) :
    ∃ w ∈ U, ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ Exc U R x y) a w ∧
      (q = w ∨ q ∉ U ∧ Exc U R w q) := by
  suffices H : ∃ w ∈ U, ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ Exc U R x y) a w ∧ (q = w ∨ Exc U R w q) by
    obtain ⟨w, hw, h1, h2⟩ := H
    by_cases hq : q ∈ U
    · refine ⟨q, hq, ?_, .inl rfl⟩
      rcases h2 with rfl | h2
      · exact h1
      · exact h1.tail ⟨hw, hq, h2⟩
    · exact ⟨w, hw, h1, h2.imp_right fun h => ⟨hq, h⟩⟩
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
  rcases hq with rfl | ⟨hn, -⟩
  · exact key
  · exact absurd hb hn

theorem reach_iff_confined_all_iff :
    (∀ a ∈ U, ∀ b, (ReflTransGen R a b ↔ ReflTransGen (Within U R) a b)) ↔ NoExit U R := by
  refine ⟨fun h a b ha hab => confined_mem ha ((h a ha b).1 (.single hab)), fun h a ha b =>
    ⟨fun r => ?_, confined_reach⟩⟩
  induction r with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨confined_mem ha ih, h _ _ (confined_mem ha ih) hs, hs⟩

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
  rcases hq with hq | ⟨-, e⟩
  · obtain rfl : y = wx := congrArg Prod.fst hq
    exact key
  · exact key.trans (h wx _ e)

/-! ## Tests that see only part of the system -/

namespace Examples.LateExit

/-- Contexts `0, 1, 2, …` are passed one after the other with the bearer unchanged; only the step into
context `n + 1` may change it, and only if `e` allows. -/
def S (n : ℕ) (e : Prop) (p q : Bool × ℕ) : Prop :=
  q.2 = p.2 + 1 ∧ (q.1 = p.1 ∨ (e ∧ p.2 = n))

theorem same_steps {n : ℕ} {e e' : Prop} {p q : Bool × ℕ} (h : p.2 < n) : S n e p q ↔ S n e' p q := by
  have : p.2 ≠ n := h.ne
  simp [S, this]

theorem inContext_false {n : ℕ} {e : Prop} (x y : Bool) : ¬ InContext (S n e) 0 x y :=
  fun h => absurd h.1 (by simp)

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

theorem no_label_bound_criterion (n : ℕ) (K : (Bool × ℕ → Bool × ℕ → Prop) → Prop)
    (hK : ∀ T T' : Bool × ℕ → Bool × ℕ → Prop, (∀ p q, p.2 < n → (T p q ↔ T' p q)) → (K T ↔ K T')) :
    ¬ ∀ T, K T ↔ ∀ x y, Reachable T 0 x y ↔ ReflTransGen (InContext T 0) x y := fun h =>
  not_fixed n ((h _).1 ((hK _ _ fun _ _ hp => same_steps hp).1 ((h _).2 (fixed n))))

/-- `StepsFrom T k a b`: `b` is reached from `a` by exactly `k` steps. -/
inductive StepsFrom {X : Type} (T : X → X → Prop) : ℕ → X → X → Prop
  | nil a : StepsFrom T 0 a a
  | tail {k a b c} : StepsFrom T k a b → T b c → StepsFrom T (k + 1) a c

theorem no_radius_criterion (n : ℕ) (K : (Bool × ℕ → Bool × ℕ → Prop) → Prop)
    (hK : ∀ T T' : Bool × ℕ → Bool × ℕ → Prop,
      (∀ x k p, k < n → StepsFrom T k (x, 0) p → ∀ q, T p q ↔ T' p q) → (K T ↔ K T')) :
    ¬ ∀ T, K T ↔ ∀ x y, Reachable T 0 x y ↔ ReflTransGen (InContext T 0) x y := by
  intro h
  have ctx : ∀ e k x p, StepsFrom (S n e) k (x, 0) p → p.2 = k := by
    intro e k x p hp
    generalize ha : (x, 0) = a at hp
    induction hp with
    | nil => subst ha; rfl
    | tail _ hs ih => rw [hs.1, ih ha]
  exact not_fixed n ((h _).1 ((hK (S n False) (S n True) fun x k p hk hp q =>
    same_steps ((ctx _ _ _ _ hp).trans_lt hk)).1 ((h _).2 (fixed n))))

end Examples.LateExit

end Cascade.Excursion.Confinement
