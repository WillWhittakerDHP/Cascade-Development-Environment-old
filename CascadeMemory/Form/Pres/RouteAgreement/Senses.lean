import Cascade.Answer.Contract
import Form.Distance
import Form.Generated
import Cascade.Language.Identifications
import Cascade.Assembly

/-!
# Three senses of "route agreement"

* Sense A, `Cascade.Answer.Route.agree`: one procedure is sound for `Correct` under `Pre`.  It is a property of a single
  route.  Two routes that have it can answer one question differently when `Correct` is not functional
  (`senseA_not_crossRoute`), and a route that has it need not answer at all (`senseA_not_answers`).
* Sense B, `Cascade.Agreement.Agree (Form.Pres.routeObs P) G H`: two completions answer every bounded route question
  alike.  It is an equivalence between completions (`Cascade.Agreement.agree_equivalence`), and it lets one completion
  stand for the other in any bounded route question (`Form.Pres.agree_route_iff`).  It gives neither homomorphic
  equivalence nor the generated identification (`senseB_not_identity`).
* Sense C, `Cascade.Assembly.route_agree`: a listed computation agrees with `Cascade.Listed.eval` on the joint list, up
  to `Cascade.Listed.Agree`.  It is total and exact against the listed evaluator and has no hypothesis.

The decision procedure for sense B is itself a route with sense A (`routeAgreeRoute`).
-/

open Cascade.Answer

namespace Cascade.Form.Pres.RouteAgreement

/-! ## Sense A does not give agreement between two routes when `Correct` is not functional -/

/-- A non-functional correctness relation: any answer at most the question is correct. -/
def LeC (q a : Nat) : Prop := a ≤ q

def r0 : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .answer 0
  agree := fun q a _ h => by cases h; exact Nat.zero_le q

def rSelf : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => .answer q
  agree := fun q a _ h => by cases h; exact Nat.le_refl q

theorem senseA_not_crossRoute :
    r0.exec 1 = .answer 0 ∧ rSelf.exec 1 = .answer 1 ∧ (0 : Nat) ≠ 1 :=
  ⟨rfl, rfl, by decide⟩

/-- Two single routes answer alike once the correctness relation is functional, which sense A does not supply;
`Cascade.Answer.answers_agree` says the same of the answers of `dispatch`. -/
theorem senseA_crossRoute_of_functional {ι Q α : Type} {C : Q → α → Prop}
    (hfun : ∀ q a b, C q a → C q b → a = b) {r r' : Route ι Q α C} {q : Q} {a b : α}
    (hc : r.cls q = true) (h : r.exec q = .answer a)
    (hc' : r'.cls q = true) (h' : r'.exec q = .answer b) : a = b :=
  hfun q a b (r.sound hc h) (r'.sound hc' h')

/-! ## Sense A does not give that the route answers -/

/-- A route that always declines has sense A vacuously. -/
def rDecline : Route Unit Nat Nat (fun _ _ => False) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .decline (.outsideClass "never answers")
  agree := fun _ _ _ h => by cases h

theorem senseA_not_answers : ∀ q a, rDecline.exec q ≠ .answer a := by
  intro q a h; cases h

/-! ## Sense B does not identify completions -/

theorem senseB_not_identity :
    (∃ (P : Form.Pres) (G H : Form.Comp), Cascade.Agreement.Agree (Form.Pres.routeObs P) G H ∧
        ¬ Cascade.Language.Completions.HomEq P G H) ∧
    (∃ (P : Form.Pres) (G H : Form.Comp), Cascade.Agreement.Agree (Form.Pres.routeObs P) G H ∧
        ¬ P.Generated G H) :=
  ⟨⟨_, _, _, Cascade.Language.Completions.Middle.route_agree_not_homEq⟩,
   ⟨_, _, _, Form.Pres.TwoLoops.route_agree_not_generated⟩⟩

/-! ## The decision procedure for sense B is a route with sense A -/

/-- Questions: pairs of structures for a fixed presentation. Correct answer: `b = true` iff the
two route-agree (sense B). -/
def RouteAgreeCorrect (P : Form.Pres) (q : Form.Comp × Form.Comp) (b : Bool) : Prop :=
  (b = true ↔ Cascade.Agreement.Agree (Form.Pres.routeObs P) q.1 q.2)

/-- `Form.Pres.routeAgree?` as a certified route: its sense-A "route agreement" field is exactly
the correctness of the sense-B decider (`routeAgree?_eq_some`). -/
def routeAgreeRoute (P : Form.Pres) : Route Unit (Form.Comp × Form.Comp) Bool (RouteAgreeCorrect P) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => match P.routeAgree? q.1 q.2 with
    | some b => .answer b
    | none => .decline (.outsideClass "containment unsound or not completions")
  agree := fun q a _ h => by
    split at h
    · next b hb =>
      cases h
      exact ((Form.Pres.routeAgree?_eq_some (P := P)).1 hb).2.2.2
    · cases h

theorem routeAgreeRoute_true {P : Form.Pres} {G H : Form.Comp}
    (h : (routeAgreeRoute P).exec (G, H) = .answer true) :
    Cascade.Agreement.Agree (Form.Pres.routeObs P) G H :=
  ((routeAgreeRoute P).sound rfl h).1 rfl

end Cascade.Form.Pres.RouteAgreement
