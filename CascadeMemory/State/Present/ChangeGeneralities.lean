import CascadeMemory.State.Present.ContinuingCondition
import CascadeMemory.State.Present.FreeBeyondOrganization
import Form.Generated

/-!
# General facts behind statements about a change of organization

* A function is constant along the steps of a relation iff it is constant on the equivalence they generate
  (`const_eqvGen_iff`).  Being told by some readings and conserved by some steps is the case of a union of two
  relations (`told_and_conserved_iff_const`).
* Some map conserved by every step separates two cases iff the steps do not join them: a case of
  `condition_carried_iff` (`conserved_separates_iff_of_carried`).
* Dated readings tell whether an attribute changed exactly when one reading tells the attribute, on any set of pairs of
  cases that has each case with itself and with those of equal reading (`change_told_on_iff`).
* Some mode of a fixed arrangement joins `a` to `b` iff its links do (`exists_mode_route_iff`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.ChangeGeneralities

open Relation (ReflTransGen EqvGen)
open Observation (Resolves)

theorem const_eqvGen_iff {M A : Type} (r : M → M → Prop) (f : M → A) :
    (∀ x y, EqvGen r x y → f x = f y) ↔ ∀ x y, r x y → f x = f y :=
  ⟨fun h x y hr => h x y (.rel _ _ hr), fun h _ _ hr => _root_.Form.Pres.eqvGen_invariant f h hr⟩

theorem told_and_conserved_iff_const {M O A E : Type} (obs : E → M → O) (τ : E → M → M → Prop) (N : Set E)
    (f : M → A) :
    (Resolves Set.univ (fun m (e : N) => obs e m) f ∧ ∀ e ∈ N, ∀ x y, τ e x y → f x = f y) ↔
      ∀ x y, EqvGen (fun x y => (∀ e ∈ N, obs e x = obs e y) ∨ ∃ e ∈ N, τ e x y) x y → f x = f y := by
  rw [const_eqvGen_iff]
  simp only [Resolves, Set.mem_univ, true_implies, funext_iff, Subtype.forall]
  exact ⟨fun h x y => Or.rec (h.1 x y) fun ⟨e, he, t⟩ => h.2 e he x y t,
    fun h => ⟨fun x y e => h x y (.inl e), fun e he x y t => h x y (.inr ⟨e, he, t⟩)⟩⟩

theorem conserved_separates_iff_of_carried {M : Type} (τ : M → M → Prop) (w w' : M) :
    (∃ (Org : Type) (org : M → Org), (∀ x y, τ x y → org x = org y) ∧ org w ≠ org w') ↔ ¬ EqvGen τ w w' := by
  rw [← condition_carried_iff τ w w' True]
  constructor
  · rintro ⟨_, org, h, hne⟩ ⟨-, hd⟩
    have := hd (fun m => org w = org m) ⟨fun a b t => congrArg (org w = ·) (h a b t), by simp⟩
    exact hne (of_eq_true this)
  · intro h
    by_contra hn
    push Not at hn
    exact h ⟨⟨fun _ => True, fun _ _ _ => rfl, rfl⟩, fun c hc => (hn Prop c hc.1).symm.trans hc.2⟩

theorem change_told_on_iff {M O A : Type} {Γ : Set M} {obs : M → O} {q : M → A} {H : Set (M × M)}
    (hH : H ⊆ Γ ×ˢ Γ) (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m' → (m, m') ∈ H) :
    Resolves H (fun h => (obs h.1, obs h.2)) (fun h => q h.1 = q h.2) ↔ Resolves Γ obs q := by
  constructor
  · intro hr m hm m' hm' e
    exact (hr (m, m) (h m hm m hm rfl) (m, m') (h m hm m' hm' e) (Prod.ext rfl e)).mp rfl
  · rintro hr ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    simp only [Prod.mk.injEq] at e
    simp only [hr a (hH hab).1 c (hH hcd).1 e.1, hr b (hH hab).2 d (hH hcd).2 e.2]

theorem exists_mode_route_iff {N : Type} (L : N → N → Prop) (a b : N) :
    (∃ p : Present N, p.org = ⟨L⟩ ∧ ReflTransGen (effective p) a b) ↔ ReflTransGen L a b := by
  constructor
  · rintro ⟨⟨_, m⟩, rfl, h⟩
    exact ReflTransGen.mono (p := L) (fun _ _ k => k.1) _ _ h
  · exact fun h => ⟨⟨⟨L⟩, fun _ _ => true⟩, rfl, ReflTransGen.mono (r := L) (fun _ _ k => ⟨k, rfl⟩) _ _ h⟩

end Cascade.State.Present.ChangeGeneralities
