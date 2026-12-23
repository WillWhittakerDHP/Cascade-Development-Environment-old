import Cascade.Observation

/-!
# What symmetric records and local views leave open

Records unchanged by a transformation of the situations settle no question whose answer the transformation changes:
rotating an assembly leaves membership and connection alone and changes a compass designation, and exchanging two places
that agree on every record changes which bearer is at each.  `exists_invariant_resolves_iff` says that this is the only
obstruction when the transformations and their inverses keep the family.  A supply that settles such a question (a
landmark, a boundary, a named connection point) is therefore not itself unchanged by the transformations.

A view that records dependence only between near components says nothing of the others: `resolves_near_iff`.
-/

set_option autoImplicit false

namespace Cascade.Observation

/-- `T` is any set of transformations under which the family and its complement are closed. -/
theorem exists_invariant_resolves_iff {M A : Type} {Γ : Set M} {T : Set (M → M)}
    (hΓ : ∀ t ∈ T, ∀ m, t m ∈ Γ ↔ m ∈ Γ) (q : M → A) :
    (∃ (O : Type) (obs : M → O), (∀ t ∈ T, ∀ m, obs (t m) = obs m) ∧ Resolves Γ obs q) ↔
      ∀ t ∈ T, ∀ m ∈ Γ, q (t m) = q m := by
  constructor
  · rintro ⟨O, obs, hobs, h⟩ t ht m hm
    exact h _ ((hΓ t ht m).2 hm) m hm (hobs t ht m)
  · refine fun h => ⟨Set A, fun m => {a | m ∈ Γ ∧ q m = a}, fun t ht m => Set.ext fun a => ?_, fun m hm m' _ e => ?_⟩
    · exact and_congr (hΓ t ht m) Iff.rfl |>.trans (and_congr_right fun hm => by rw [h t ht m hm])
    · exact ((Set.ext_iff.1 e (q m)).1 ⟨hm, rfl⟩).2.symm

/-- `D x y` says that `y` depends on `x`, and `N` which pairs are near.  Nearness restricts nothing here: every `D` is
possible, whatever `N` is. -/
theorem resolves_near_iff {V : Type} (N : V → V → Prop) (a b : V) :
    Resolves Set.univ (fun D : V → V → Prop => fun x y => N x y ∧ D x y) (fun D => D a b) ↔ N a b := by
  refine ⟨fun h => ?_, fun h D _ D' _ e => by simpa [h] using congrFun₂ e a b⟩
  by_contra hN
  have := h (fun _ _ => False) trivial (fun x y => x = a ∧ y = b) trivial
    (funext₂ fun x y => propext (by constructor <;> rintro ⟨h, h'⟩ <;> simp_all))
  simp at this

end Cascade.Observation
