import CascadeMemory.Observation.Views.CommonInformation
import CascadeMemory.Observation.Filtering.Counterexamples
import Mathlib.Order.Setoid.Basic

/-!
# Components of cases and the join of the two readings

Two cases have one incidence component exactly when they are joined by steps that each keep the inside or the
outside value (`K_eq_iff`).  So the components are the classes of the join interface
(`Form.Glue.JoinInterface.joinSetoid`) and of the links of a case family, and depend only on which cases share
a value, not on the values no case has.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views.CommonInformation

open Cascade.Assembly

section Cases
variable {Case A B : Type} {inside : Case → A} {outside : Case → B}

theorem K_eq_iff {c c' : Case} :
    K inside outside c = K inside outside c' ↔ (Setoid.ker inside ⊔ Setoid.ker outside) c c' := by
  constructor
  · let r := Setoid.ker inside ⊔ Setoid.ker outside
    have hi : ∀ {a b}, inside a = inside b → r a b := fun h => le_sup_left (a := Setoid.ker inside) h
    have ho : ∀ {a b}, outside a = outside b → r a b := fun h => le_sup_right (b := Setoid.ker outside) h
    intro h
    -- the class of a case is readable from either value
    obtain ⟨e, he, h'⟩ := (congrFun (common_determined inside outside (fun a d => ∃ e, inside e = a ∧ r e d)
      (fun b d => ∃ e, outside e = b ∧ r e d) (fun c => funext fun d => propext
        ⟨fun ⟨e, he, h⟩ => ⟨c, rfl, r.trans (hi he.symm) h⟩,
          fun ⟨e, he, h⟩ => ⟨c, rfl, r.trans (ho he.symm) h⟩⟩) c c' h) c').mpr ⟨c', rfl, r.refl _⟩
    exact r.trans (hi he.symm) h'
  · exact fun h => (sup_le (c := Setoid.ker (K inside outside))
      (fun a b (e : inside a = inside b) => congrArg (fun x => Quot.mk _ (Sum.inl x)) e)
      (fun a b (e : outside a = outside b) => by
        rw [Setoid.ker_def, K_eq_outside, K_eq_outside, e])) h

theorem determines_outside_iff {L : Type} (q : A → L) :
    Determines outside (fun c => q (inside c)) ↔
      Determines (K inside outside) fun c => q (inside c) :=
  ⟨fun h _ _ e => (sup_le (c := Setoid.ker fun c => q (inside c))
      (fun _ _ (e : inside _ = inside _) => congrArg q e) (fun a b => h a b)) (K_eq_iff.1 e),
    fun h c c' e => h c c' (by rw [K_eq_outside, K_eq_outside, e])⟩

theorem K_comp_iff {A' B' : Type} {i : A → A'} {j : B → B'}
    (hi : ∀ c c', i (inside c) = i (inside c') → inside c = inside c')
    (hj : ∀ c c', j (outside c) = j (outside c') → outside c = outside c') {c c' : Case} :
    K (i ∘ inside) (j ∘ outside) c = K (i ∘ inside) (j ∘ outside) c' ↔
      K inside outside c = K inside outside c' := by
  have h₁ : Setoid.ker (i ∘ inside) = Setoid.ker inside := Setoid.ext fun a b => ⟨hi a b, congrArg i⟩
  have h₂ : Setoid.ker (j ∘ outside) = Setoid.ker outside := Setoid.ext fun a b => ⟨hj a b, congrArg j⟩
  rw [K_eq_iff, K_eq_iff, h₁, h₂]

end Cases

section Family
variable {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)

theorem K_eq_iff_link (m m' : Γ) :
    K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m = K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m' ↔
      Relation.EqvGen (Surgery.Zigzag.Link S) m m' := by
  constructor
  · intro h
    have hle : Setoid.ker (fun c : Γ => S.ins c) ⊔ Setoid.ker (fun c : Γ => S.out c) ≤
        (Relation.EqvGen.setoid (Surgery.Zigzag.Link S)).comap Subtype.val :=
      sup_le (fun a b e => Relation.EqvGen.rel _ _ ⟨a.2, b.2, .inl e⟩)
        fun a b e => Relation.EqvGen.rel _ _ ⟨a.2, b.2, .inr e⟩
    exact hle (K_eq_iff.1 h)
  · refine Filtering.Counterexamples.const_of_eqvGen S (fun x => Quot.mk _ (Sum.inl x)) fun a ha b hb e => ?_
    exact (K_eq_outside (fun c : Γ => S.ins c) (fun c : Γ => S.out c) ⟨a, ha⟩).trans
      ((congrArg (fun y => Quot.mk _ (Sum.inr y)) e).trans (K_eq_outside _ _ (⟨b, hb⟩ : Γ)).symm)

/-- With `Filtering.Counterexamples.iface_converse_iff_zigzag` and `retains_all_iff`, `retains_all_iff'`: every
inside target that the outside resolves on `Γ` factors through the interface exactly when the interface keeps
every label readable from both sides, and exactly when its fibres on `Γ` are the components. -/
theorem zigzag_iff_determines_K :
    Surgery.Zigzag.Zigzag S ↔ Determines (fun m : Γ => S.ι (S.ins m))
      (K (fun c : Γ => S.ins c) (fun c : Γ => S.out c)) :=
  ⟨fun h m m' e => (K_eq_iff_link S m m').2 (h m m.2 m' m'.2 e),
    fun h m hm m' hm' e => (K_eq_iff_link S ⟨m, hm⟩ ⟨m', hm'⟩).1 (h _ _ e)⟩

end Family

end Cascade.Observation.Views.CommonInformation
