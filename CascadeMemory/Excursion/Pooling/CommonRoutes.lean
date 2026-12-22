import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Lattice.Disjoint

/-!
# One route in every member, and routes that survive a change

For a family of step relations `R c`, "`b` can be reached from `a` in every member" leaves the route free to
differ from member to member.  "One route is available in every member" does not.

* `common_iff`: one route works in every member iff there is a route in the intersection of the members.
  The intersection is therefore the exact summary for the second question, as the union is not for reach in
  some member (`Cascade.Excursion.Pooling.pooled_exact_iff`).
* `Examples.EitherSide.reached_not_common`: for the first question the intersection says too little.  Each
  of two members connects the ends, through different middles, and the intersection has no step at all.
* `survives_of_avoiding`: a route whose stops avoid `m` survives any change that keeps the steps not
  touching `m`.  `one_survives`: of two routes from `a` with disjoint stops, such a change leaves one.
* `lost_of_all_through`: if every route from `a` to `b` stops at `m`, a change that adds no step and leaves
  none into `m` disconnects them.

That a change keeps the steps not touching `m` is a premise about the change.  Read off the surviving route
itself it would assume the conclusion.
-/

namespace Cascade.Excursion.Pooling.CommonRoutes

open Relation

section General
variable {X C : Type*}

/-- **One route is available in every member iff the intersection has a route.**  The route is the list `l`
of its stops after `a`, ending at `b`. -/
theorem common_iff (R : C → X → X → Prop) {a b : X} :
    (∃ l : List X, (a :: l).getLast (List.cons_ne_nil _ _) = b ∧ ∀ c, List.IsChain (R c) (a :: l)) ↔
      ReflTransGen (fun x y => ∀ c, R c x y) a b := by
  constructor
  · rintro ⟨l, hb, h⟩
    have key : List.IsChain (fun x y => ∀ c, R c x y) (a :: l) := by
      clear hb
      induction l generalizing a with
      | nil => exact List.isChain_singleton _
      | cons y l ih =>
        exact List.isChain_cons_cons.2 ⟨fun c => (List.isChain_cons_cons.1 (h c)).1,
          ih fun c => (List.isChain_cons_cons.1 (h c)).2⟩
    clear h
    induction l generalizing a with
    | nil => exact hb ▸ .refl
    | cons y l ih =>
      have := List.isChain_cons_cons.1 key
      exact .head this.1 (ih (by simpa using hb) this.2)
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl, fun _ => List.isChain_singleton _⟩
    | @head x y h _ ih =>
      obtain ⟨l, hb, hl⟩ := ih
      exact ⟨y :: l, by simpa using hb, fun c => List.isChain_cons_cons.2 ⟨h c, hl c⟩⟩

/-- Routes from `a` whose every stop after `a` is in `I` or is the end `b`. -/
def Via (r : X → X → Prop) (I : Set X) (a b : X) : Prop :=
  TransGen (fun x y => r x y ∧ (y ∈ I ∨ y = b)) a b

/-- The change from `r` to `r'` keeps every step not touching `m`. -/
def KeepsAway (r r' : X → X → Prop) (m : X) : Prop := ∀ x y, x ≠ m → y ≠ m → r x y → r' x y

/-- **A route whose stops avoid `m` survives** a change that keeps the steps not touching `m`. -/
theorem survives_of_avoiding {r r' : X → X → Prop} {I : Set X} {m a b : X} (hk : KeepsAway r r' m)
    (hI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m) (h : Via r I a b) : Via r' I a b := by
  have ne : ∀ {y}, y ∈ I ∨ y = b → y ≠ m := by
    rintro y (hy | rfl) rfl
    exacts [hI hy, hb rfl]
  have key : ∀ z, TransGen (fun x y => r x y ∧ (y ∈ I ∨ y = b)) a z →
      TransGen (fun x y => r' x y ∧ (y ∈ I ∨ y = b)) a z ∧ z ≠ m := by
    intro z h
    induction h with
    | single h => exact ⟨.single ⟨hk _ _ ha (ne h.2) h.1, h.2⟩, ne h.2⟩
    | tail _ h ih => exact ⟨ih.1.tail ⟨hk _ _ ih.2 (ne h.2) h.1, h.2⟩, ne h.2⟩
  exact (key b h).1

/-- **Of two routes with disjoint stops, one survives** a change confined to steps touching one place. -/
theorem one_survives {r r' : X → X → Prop} {I J : Set X} {m a b c : X} (hk : KeepsAway r r' m)
    (hd : Disjoint I J) (ha : a ≠ m) (hb : b ≠ m) (hc : c ≠ m) (h1 : Via r I a b) (h2 : Via r J a c) :
    Via r' I a b ∨ Via r' J a c := by
  by_cases hm : m ∈ I
  · exact .inr (survives_of_avoiding hk (fun h => Set.disjoint_left.1 hd hm h) ha hc h2)
  · exact .inl (survives_of_avoiding hk hm ha hb h1)

/-- **If every route stops at `m`, closing `m` disconnects the ends.** -/
theorem lost_of_all_through {r r' : X → X → Prop} {m a b : X} (hsub : ∀ x y, r' x y → r x y)
    (hin : ∀ x, ¬ r' x m) (hall : ¬ Via r {x | x ≠ m} a b) : ¬ TransGen r' a b := fun h =>
  hall (TransGen.mono (fun x y hxy => ⟨hsub x y hxy, .inl fun e : y = m => hin x (e ▸ hxy)⟩) _ _ h)

end General

namespace Examples.EitherSide

/-- From `0` to `3`: member `true` goes by `1`, member `false` by `2`. -/
def R (c : Bool) (x y : Fin 4) : Prop :=
  let m : Fin 4 := if c then 1 else 2
  (x = 0 ∧ y = m) ∨ (x = m ∧ y = 3)

/-- **Every member connects the ends, and no route is common.** -/
theorem reached_not_common :
    (∀ c, ReflTransGen (R c) 0 3) ∧ ¬ ReflTransGen (fun x y => ∀ c, R c x y) 0 3 := by
  refine ⟨fun c => .tail (.single (.inl ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩), fun h => ?_⟩
  obtain h | ⟨y, h, _⟩ := ReflTransGen.cases_head h
  · exact absurd h (by decide)
  · have h1 := h true
    have h2 := h false
    simp only [R, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)

end Examples.EitherSide

end Cascade.Excursion.Pooling.CommonRoutes
