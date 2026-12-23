import CascadeMemory.Organization.Sections.BorneConditions
import CascadeMemory.Organization.Views.BooleanReadings
import CascadeMemory.Form.Splits.Closure.Basic

/-!
# What regrouping keeps of memberships, admission and wires

Regrouping the participants keeps their varying membership: an organization with conditions is a choice, in each
group, of an organization of that group with conditions (`regroupMembers`).  An admission remains a condition on each
group separately exactly when it splits along the grouping (`isBox_regroup_iff_splits`), that is, by
`Form.Splits.splits_iff_conj`, when it is a conjunction of conditions each reading one group; laws that each stay
inside a group are of this kind.  A wire that equates coordinates in two groups, with at least two values, is not
(`wire_not_isBox`): admission and wire are still there, since `regroup` is a bijection, but as a relation between the
groups.  The values may be `Option (St b)`, so that a law can read who is a member, and a coordinate whose meaning
depends on the membership of another is a law on both.
-/

set_option autoImplicit false

namespace Cascade.Organization.Sections

open Views.BooleanReadings Form.Splits

variable {B G : Type} (V : B → Type) (g : B → G)

/-- An organization of all participants with their conditions, as one organization with conditions in each group. -/
noncomputable def regroupMembers :
    (Σ m : Set B, Asg V m) ≃ ∀ k, Σ m : Set {b // g b = k}, Asg (fun b => V b.1) m :=
  (sigma_equiv_padded V).trans ((regroup (fun b => Option (V b)) g).trans
    (Equiv.piCongrRight fun k => (sigma_equiv_padded fun b : {b // g b = k} => V b.1).symm))

theorem mem_regroupMembers (x : Σ m : Set B, Asg V m) (k : G) (b : {b // g b = k}) :
    b ∈ (regroupMembers V g x k).1 ↔ b.1 ∈ x.1 := by
  change (pad V x.2 b.1).isSome = true ↔ _
  by_cases h : b.1 ∈ x.1 <;> simp [pad, h]

theorem isBox_regroup_iff_splits (C : Set (∀ b, V b)) : IsBox (regroup V g '' C) ↔ Splits g C := by
  constructor
  · rintro ⟨A, hA⟩ y hy
    have h : regroup V g (glue g y) ∈ Set.pi Set.univ A := fun k _ => by
      have h1 : regroup V g (y k) ∈ Set.pi Set.univ A := hA ▸ ⟨_, hy k, rfl⟩
      have h2 : regroup V g (glue g y) k = regroup V g (y k) k := by
        funext ⟨b, hb⟩; subst hb; rfl
      rw [h2]; exact h1 k trivial
    rw [← hA] at h
    obtain ⟨x, hx, he⟩ := h
    exact (regroup V g).injective he ▸ hx
  · intro h
    refine ⟨fun k => {z | ∃ x ∈ C, regroup V g x k = z}, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩ k _; exact ⟨x, hx, rfl⟩
    · choose x hx he using fun k => hy k trivial
      refine ⟨_, h x hx, funext fun k => ?_⟩
      rw [← he k]; funext ⟨b, hb⟩; subst hb; rfl

theorem wire_not_isBox {X : Type} [Nontrivial X] {b b' : B} (h : g b ≠ g b') :
    ¬ IsBox (regroup (fun _ => X) g '' {x | x b = x b'}) := by
  rintro ⟨A, hA⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have hc (u : X) (k : G) : (fun _ => u) ∈ A k := by
    have : regroup (fun _ => X) g (fun _ => u) ∈ Set.pi Set.univ A := hA ▸ ⟨_, rfl, rfl⟩
    exact this k trivial
  classical
  have : (fun k _ => if k = g b then u else v) ∈ Set.pi Set.univ A := fun k _ => by
    by_cases hk : k = g b <;> simp [hk, hc]
  rw [← hA] at this
  obtain ⟨x, hx, he⟩ := this
  have h1 : x b = u := (congrFun (congrFun he (g b)) ⟨b, rfl⟩).trans (if_pos rfl)
  have h2 : x b' = v := (congrFun (congrFun he (g b')) ⟨b', rfl⟩).trans (if_neg h.symm)
  exact huv (h1.symm.trans (Eq.trans hx h2))

end Cascade.Organization.Sections
