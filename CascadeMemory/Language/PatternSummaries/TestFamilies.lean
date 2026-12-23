import CascadeMemory.Language.PatternSummaries.DescriptionOperations

/-!
# Which tests force which invariants

The tests need only contain `(· = T)` for each pattern `T` that they are to see: any such family, in particular any
syntactic language that defines every pattern, forces the same support and clipped multiplicities as all predicates
(`A = Set.univ`).  When constituents with the empty pattern are to be invisible, so that no test holds of `∅`, take
`A = {T | T.Nonempty}`: the empty pattern leaves the support and the counts.  With `n` properties, an invariant that
determines the multiplicities clipped at `r` has a codomain of at least `(r + 1) ^ 2 ^ n` elements.
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

variable {F : Type} [Fintype F] [DecidableEq F] {X Y : Type} [Fintype X] [Fintype Y]

theorem exists_iff_supp_on (Φ : Set (Finset F → Prop)) (A : Set (Finset F)) (hA : ∀ T ∈ A, (· = T) ∈ Φ)
    (hΦ : ∀ φ ∈ Φ, ∀ T, φ T → T ∈ A) (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ ∈ Φ, (∃ x, φ (t x)) ↔ ∃ y, φ (u y)) ↔ ∀ T ∈ A, T ∈ supp t ↔ T ∈ supp u := by
  simp only [mem_supp]
  refine ⟨fun h T hT => h _ (hA T hT), fun h φ hφ => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (h _ (hΦ φ hφ _ hx)).1 ⟨x, rfl⟩
    exact ⟨y, hy ▸ hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (h _ (hΦ φ hφ _ hy)).2 ⟨y, rfl⟩
    exact ⟨x, hx ▸ hy⟩

theorem count_iff_clipped_on (Φ : Set (Finset F → Prop)) (A : Set (Finset F)) (hA : ∀ T ∈ A, (· = T) ∈ Φ)
    (hΦ : ∀ φ ∈ Φ, ∀ T, φ T → T ∈ A) (r : ℕ) (t : X → Finset F) (u : Y → Finset F) :
    (∀ φ ∈ Φ, ∀ [DecidablePred φ], ∀ j ≤ r,
        j ≤ (univ.filter fun x => φ (t x)).card ↔ j ≤ (univ.filter fun y => φ (u y)).card) ↔
      ∀ T ∈ A, min (mult t T) r = min (mult u T) r := by
  refine ⟨fun h T hT => (clip_iff _ _ _).1 (h _ (hA T hT)), fun h φ hφ _ => ?_⟩
  rw [clip_iff, card_filter_eq_sum_mult t, card_filter_eq_sum_mult u, min_sum_clip, min_sum_clip (a := mult u)]
  exact congrArg (min · r) (sum_congr rfl fun T hT => h T (hΦ φ hφ T (mem_filter.1 hT).2))

theorem iso_iff_mult_on (A : Set (Finset F)) [DecidablePred (· ∈ A)] (t : X → Finset F) (u : Y → Finset F) :
    (∃ e : {x // t x ∈ A} ≃ {y // u y ∈ A}, ∀ x, u (e x) = t x) ↔ ∀ T ∈ A, mult t T = mult u T := by
  rw [← Congruence.desc_eq_iff_iso (fun x : {x // t x ∈ A} => t x) fun y : {y // u y ∈ A} => u y,
    Congruence.desc_sel t (· ∈ A), Congruence.desc_sel u (· ∈ A), Multiset.ext]
  simp only [Congruence.sel, Multiset.count_filter, Congruence.mult_eq_count]
  exact forall_congr' fun T => by split <;> simp [*]

theorem clipped_invariant_card (r : ℕ) {β : Type} [Fintype β] (ι : ∀ (X : Type) [Fintype X], (X → Finset F) → β)
    (hι : ∀ (X Y : Type) [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F),
      ι X t = ι Y u → ∀ T, min (mult t T) r = min (mult u T) r) :
    (r + 1) ^ 2 ^ Fintype.card F ≤ Fintype.card β := by
  have key (c : Finset F → Fin (r + 1)) (T : Finset F) : mult (fun x : Σ T, Fin (c T) => x.1) T = c T := by
    rw [mult, ← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype T)]
    simp
  have hinj : Function.Injective fun c : Finset F → Fin (r + 1) => ι (Σ T, Fin (c T)) Sigma.fst := fun c d h =>
    funext fun T => Fin.ext (by have := hι _ _ _ _ h T; rw [key, key] at this; omega)
  simpa using Fintype.card_le_of_injective _ hinj

end Cascade.Language.PatternSummaries
