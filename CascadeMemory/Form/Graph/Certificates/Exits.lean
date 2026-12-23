import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import Cascade.Excursion

/-!
# Forced exits, and separation in both directions

A route that gets out of a set whose only exit is `D` passes `D`. The theorem applies to each member of a
family of networks, with its own set, start and steps; that something outside is reached at all is a separate
premise in each. A sealed split with no interface vertex separates its two sides along steps taken in either
direction, where a cut closed under forward steps separates one way only.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

variable {V : Type*} {R : V → V → Prop}

theorem reach_forced_exit {U : Set V} {D s b : V} (hD : ∀ x y, x ∈ U → R x y → y ∉ U → y = D)
    (hs : s ∈ U) (hb : b ∉ U) (h : ReflTransGen R s b) : ReflTransGen R s D := by
  by_contra hn
  exact hb (rtg_invariant {y | y ∈ U ∧ ReflTransGen R s y} (fun x y e hx =>
    ⟨by_contra fun hy => hn (hD x y hx.1 e hy ▸ hx.2.tail e), hx.2.tail e⟩) h ⟨hs, .refl⟩).1

/-- From `0`, with `D = 2`: without steps the exit condition holds and `2` is not reached; with the one step
`0 → 1` the outside of `{0}` is reached, by another exit, and `2` is not. -/
theorem forced_exit_premises_needed :
    ((∀ x y : Fin 3, x ∈ ({0} : Set (Fin 3)) → False → y ∉ ({0} : Set (Fin 3)) → y = 2) ∧
        ¬ ReflTransGen (fun _ _ : Fin 3 => False) 0 2) ∧
      (∃ b ∉ ({0} : Set (Fin 3)), ReflTransGen (fun x y : Fin 3 => x = 0 ∧ y = 1) 0 b) ∧
        ¬ ReflTransGen (fun x y : Fin 3 => x = 0 ∧ y = 1) 0 2 := by
  refine ⟨⟨fun _ _ _ h => h.elim, fun h => ?_⟩, ⟨1, by simp, .single ⟨rfl, rfl⟩⟩, fun h => ?_⟩
  · exact absurd (rtg_invariant {v | v = 0} (fun _ _ h => h.elim) h rfl) (by decide : ¬ (2 : Fin 3) = 0)
  · exact rtg_invariant {v | v ≠ 2} (fun _ _ ⟨_, h⟩ _ => h ▸ (by decide : (1 : Fin 3) ≠ 2)) h
      (by decide : (0 : Fin 3) ≠ 2) rfl

theorem sealed_iff_of_eqvGen {V : Type} {R : V → V → Prop} {In : V → Prop} (h : Excursion.Sealed R In fun _ => False) {a b : V}
    (hab : EqvGen R a b) : In a ↔ In b := by
  induction hab with
  | rel x y e => exact ⟨fun hx => (h.fwd x y e hx).resolve_right id, fun hy => (h.bwd x y e hy).resolve_right id⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The set `{true}` is closed under the one step `false → true`, which enters it. -/
theorem forward_closed_one_way :
    (∀ x y : Bool, x = false ∧ y = true → x ∈ ({true} : Set Bool) → y ∈ ({true} : Set Bool)) ∧
      ReflTransGen (fun x y : Bool => x = false ∧ y = true) false true :=
  ⟨fun _ _ h _ => h.2, .single ⟨rfl, rfl⟩⟩

end Cascade.Form.Graph.Certificates.CutsAndBundles
