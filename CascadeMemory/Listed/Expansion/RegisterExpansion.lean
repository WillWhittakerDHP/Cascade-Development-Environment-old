import Cascade.Answer.Field

/-!
# When listing more bearers leaves a "none" answer alone

"`x` has no successor" is read on the listed bearers, over a family of situations that stays fixed while the listing
grows.

* `no_successor_iff`: if the larger listing extends the smaller one along `e`, and in a situation every successor of
  `e x` in the larger listing is the image of a listed bearer (no unlisted successor), then the sentence has the same
  truth value in both listings there.  If this holds in every situation of the family, the answer field is the same
  (`field_eq`).
* `Examples.UnlistedSuccessor.reopens`: without the premise the answer can go from determined to underdetermined.
* `closed_necessary`: where the smaller listing shows no successor and the two readings agree, there is no unlisted
  successor.
-/

namespace Cascade.Listed.Expansion
open Cascade.Answer

variable {S B B' : Type}

/-- The larger listing agrees with the smaller on listed bearers. -/
def Extends (r : S → B → B → Prop) (r' : S → B' → B' → Prop) (e : B → B') : Prop :=
  ∀ s x y, r' s (e x) (e y) ↔ r s x y

/-- In situation `s`, every successor of `e x` in the larger listing is a listed bearer. -/
def NoUnlisted (r' : S → B' → B' → Prop) (e : B → B') (x : B) (s : S) : Prop :=
  ∀ y', r' s (e x) y' → ∃ y, e y = y'

theorem no_successor_iff {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e)
    {x : B} {s : S} (hc : NoUnlisted r' e x s) : (∀ y', ¬ r' s (e x) y') ↔ ∀ y, ¬ r s x y := by
  constructor
  · exact fun h y hy => h (e y) ((he s x y).2 hy)
  · intro h y' hy'
    obtain ⟨y, rfl⟩ := hc y' hy'
    exact h y ((he s x y).1 hy')

theorem field_eq {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e) {x : B}
    {Γ : Set S} (hc : ∀ s ∈ Γ, NoUnlisted r' e x s) :
    Field Γ (fun s => ∀ y', ¬ r' s (e x) y') = Field Γ (fun s => ∀ y, ¬ r s x y) :=
  Field.congr fun s hs => propext (no_successor_iff he (hc s hs))

theorem closed_necessary {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} {x : B} {s : S}
    (hsmall : ∀ y, ¬ r s x y) (hagree : (∀ y', ¬ r' s (e x) y') ↔ ∀ y, ¬ r s x y) : NoUnlisted r' e x s :=
  fun y' hy' => absurd hy' (hagree.2 hsmall y')

/-! ## An unlisted successor reopens the question -/

namespace Examples.UnlistedSuccessor

/-- One listed bearer; the larger listing adds one more.  Two situations: in situation `true` the listed bearer
has the unlisted one as successor. -/
def r : Bool → Unit → Unit → Prop := fun _ _ _ => False
def r' : Bool → Bool → Bool → Prop := fun s x y => s = true ∧ x = false ∧ y = true
def e : Unit → Bool := fun _ => false

theorem extends_ : Extends r r' e := fun s _ _ =>
  ⟨fun h => Bool.noConfusion h.2.2, fun h => h.elim⟩

theorem reopens :
    Field.Determined (Set.univ : Set Bool) (fun s => ∀ y, ¬ r s () y) True ∧
      Field.Underdetermined (Set.univ : Set Bool) (fun s => ∀ y', ¬ r' s (e ()) y') := by
  refine ⟨⟨⟨true, trivial⟩, fun s _ => eq_true fun _ h => h⟩, false, trivial, true, trivial, ?_⟩
  have h1 : (∀ y', ¬ r' false (e ()) y') = True := eq_true fun _ h => Bool.noConfusion h.1
  have h2 : (∀ y', ¬ r' true (e ()) y') = False := eq_false fun h => h true ⟨rfl, rfl, rfl⟩
  show (∀ y', ¬ r' false (e ()) y') ≠ (∀ y', ¬ r' true (e ()) y')
  rw [h1, h2]; exact fun h => h ▸ trivial

end Examples.UnlistedSuccessor

end Cascade.Listed.Expansion
