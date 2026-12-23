import Cascade.Observation

/-!
# What symmetric records and local views leave open

Records unchanged by a transformation of the situations settle no question whose answer the transformation changes:
rotating an assembly leaves membership and connection alone and changes a compass designation, and exchanging two places
that agree on every record changes which bearer is at each.  So a supply that settles a question whose answer the
transformations change (a landmark, a boundary, a named connection point) is not itself unchanged by them.  For this the
transformations need only keep the family.  When none leads into the family from outside either, the converse holds: a
question they do not change is resolved by some observation they do not change (`exists_invariant_resolves_iff`).

## Position and dependence

A configuration here is a pair `(p, D)`: `p` puts each component at a place, and `D x y` says that `y` depends on `x`.
A relation `R` between places holds of two components when it holds of their places, `R (p x) (p y)`; it is read from `p`
alone and says nothing of `D`.

* Position matters to a question when some relocation that leaves the dependence alone changes the answer
  (`not_resolves_dependence_iff`).
* A view that shows the places, and the dependence of some pairs chosen by their places, preserves the dependence of the
  pairs it always chooses and of no others (`resolves_dependence_iff`).  Choosing every pair preserves every dependence,
  remote ones included; choosing the near pairs loses the remote ones; choosing none, so that only places are shown,
  settles no dependence, whatever is near what.

In particular a fixed distance between two places is a constant observation, so by `Constancy.resolves_of_constant_iff` it
settles only what is already constant on the family.  Where the conditions at the two places, or the dependence between
them, are left free, it settles neither whether one condition implies the other nor which way a dependence runs.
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

theorem not_resolves_dependence_iff {V X A : Type} {Γ : Set ((V → X) × (V → V → Prop))}
    (q : (V → X) × (V → V → Prop) → A) :
    ¬ Resolves Γ Prod.snd q ↔ ∃ p p' D, (p, D) ∈ Γ ∧ (p', D) ∈ Γ ∧ q (p, D) ≠ q (p', D) := by
  simp only [Resolves, not_forall]
  constructor
  · rintro ⟨⟨p, D⟩, h, ⟨p', _⟩, h', rfl, hq⟩
    exact ⟨p, p', D, h, h', hq⟩
  · rintro ⟨p, p', D, h, h', hq⟩
    exact ⟨_, h, _, h', rfl, hq⟩

/-- `K p x y` says that the view shows the dependence of `y` on `x` when the places are `p`; for a view of near pairs it is
`near (p x) (p y)`.  The places range over `P`, and every dependence is possible at each. -/
theorem resolves_dependence_iff {V X : Type} (P : Set (V → X)) (K : (V → X) → V → V → Prop) (a b : V) :
    Resolves {c : (V → X) × (V → V → Prop) | c.1 ∈ P} (fun c => (c.1, fun x y => K c.1 x y ∧ c.2 x y))
      (fun c => c.2 a b) ↔ ∀ p ∈ P, K p a b := by
  constructor
  · intro h p hp
    by_contra hK
    have := h (p, fun _ _ => False) hp (p, fun x y => x = a ∧ y = b) hp
      (Prod.ext rfl (funext₂ fun x y => propext (by constructor <;> rintro ⟨h, h'⟩ <;> simp_all)))
    simp at this
  · rintro h ⟨p, D⟩ hp ⟨p', D'⟩ _ e
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    simpa [h p hp] using congrFun₂ e a b

end Cascade.Observation
