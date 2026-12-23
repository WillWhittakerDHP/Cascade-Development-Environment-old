import CascadeMemory.PartialClassification.Marginals.WarrantCollapse

/-!
# Warrants as laws across situations

At one fixed negative a warrant is only the exclusion it delivers (`WarrantCollapse.warrant_iff_excludes`).  Its content is
a law over the situations the presentation could be in, which can be known without knowing which one holds.  Such a law
turns every determined negative into an exclusion, but it asks for more than that: what is necessary is the warrant in
the situations where the negative arises (`negatives_exclude_iff`, `not_uniformWarrant_of_negatives_exclude`).
-/

set_option autoImplicit false

namespace Cascade.PartialClassification.NegativeWarrant

variable {σ τ X : Type*}

/-- The warrant holds in every situation of `S`: in `s`, a presentation, source or observation procedure yields the family
`Γ s` for the targets `T s`.  An exhaustive listing or a detection law is such a law, and so is an accounting of the new
positives by old ones in every situation (`detNeg_transfer`). -/
def UniformWarrant (S : Set σ) (T : σ → Set τ) (p : σ → τ → Prop) (R : σ → τ → X → Prop) (Γ : σ → Set X)
    (q : X → Prop) : Prop :=
  ∀ s ∈ S, Warrant (T s) (p s) (R s) (Γ s) q

theorem warrant_of_map {T : Set τ} {p : τ → Prop} {Γ : Set X} {q : X → Prop} {f : τ → X} (hΓ : f '' T ⊆ Γ)
    (hf : ∀ t ∈ T, p t → q (f t)) : Warrant T p (fun t x => x = f t) Γ q :=
  fun t ht hp => ⟨f t, hΓ ⟨t, ht, rfl⟩, rfl, hf t ht hp⟩

theorem negatives_exclude_iff (S : Set σ) (T : σ → Set τ) (p : σ → τ → Prop) (R : σ → τ → X → Prop) (Γ : σ → Set X)
    (q : X → Prop) :
    (∀ s ∈ S, DetNeg (Γ s) q → ∀ t ∈ T s, ¬ p s t) ↔ UniformWarrant {s ∈ S | DetNeg (Γ s) q} T p R Γ q :=
  ⟨fun h s hs => (Marginals.WarrantCollapse.warrant_iff_excludes _ hs.2.2).2 (h s hs.1 hs.2),
    fun h s hs hn => excludes (h s ⟨hs, hn⟩) hn.2⟩

/-- The second situation has a positive target whose represented positive does not correspond to it, and yields no
negative. -/
theorem not_uniformWarrant_of_negatives_exclude :
    let T : Bool → Set Unit := fun _ => Set.univ
    let p : Bool → Unit → Prop := fun s _ => s = true
    let R : Bool → Unit → Bool → Prop := fun _ _ _ => False
    let Γ : Bool → Set Bool := fun s => {s}
    (∃ s, DetNeg (Γ s) (· = true)) ∧ UniformWarrant {s | DetNeg (Γ s) (· = true)} T p R Γ (· = true) ∧
      ¬ UniformWarrant Set.univ T p R Γ (· = true) := by
  simp [UniformWarrant, Warrant, DetNeg]

end Cascade.PartialClassification.NegativeWarrant
