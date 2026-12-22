import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Lattice.Disjoint

/-!
# Routes common to every member of a family, and routes under a change

The first part concerns the intersection of a family of step relations.  A route is given by its list of stops;
compare `Cascade.Form.Graph.Certificates.CutsAndBundles.Reach.exists_walk`, which finds a walk within one edge set.
Members that each connect two ends need have no common route: `Cascade.Excursion.Disjunctive.inter_not_exact`.

The second part compares a step relation `r` with a changed one `r'`.  Survival is claimed only for routes neither
of whose ends is the changed place `m`, and the hypothesis `KeepsAway` is a premise about the change.
-/

namespace Cascade.Excursion.Pooling.CommonRoutes

open Relation

section General
variable {X C : Type*}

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

/-- Routes of at least one step from `a` to `b` whose every stop after `a` is in `I` or is `b`. -/
def Via (r : X → X → Prop) (I : Set X) (a b : X) : Prop :=
  TransGen (fun x y => r x y ∧ (y ∈ I ∨ y = b)) a b

/-- The change from `r` to `r'` keeps every step not touching `m`.  It may add steps. -/
def KeepsAway (r r' : X → X → Prop) (m : X) : Prop := ∀ x y, x ≠ m → y ≠ m → r x y → r' x y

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

theorem one_survives {r r' : X → X → Prop} {I J : Set X} {m a b c : X} (hk : KeepsAway r r' m)
    (hd : Disjoint I J) (ha : a ≠ m) (hb : b ≠ m) (hc : c ≠ m) (h1 : Via r I a b) (h2 : Via r J a c) :
    Via r' I a b ∨ Via r' J a c := by
  by_cases hm : m ∈ I
  · exact .inr (survives_of_avoiding hk (fun h => Set.disjoint_left.1 hd hm h) ha hc h2)
  · exact .inl (survives_of_avoiding hk hm ha hb h1)

theorem lost_of_all_through {r r' : X → X → Prop} {m a b : X} (hsub : ∀ x y, r' x y → r x y)
    (hin : ∀ x, ¬ r' x m) (hall : ¬ Via r {x | x ≠ m} a b) : ¬ TransGen r' a b := fun h =>
  hall (TransGen.mono (fun x y hxy => ⟨hsub x y hxy, .inl fun e : y = m => hin x (e ▸ hxy)⟩) _ _ h)

end General

end Cascade.Excursion.Pooling.CommonRoutes
