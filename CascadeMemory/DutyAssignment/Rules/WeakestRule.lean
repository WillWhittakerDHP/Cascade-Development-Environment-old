import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Common
import CascadeMemory.LawTransport.Descent.Algebra
import CascadeMemory.LawTransport.Descent.PipesOutlets

/-!
# The weakest sufficient rule judged on recorded facts

Histories `H`; `L : Set H` the histories meeting the existing duties; `G : Set H` the histories where the service
succeeds; `p : H → V` the facts on which a proposed additional duty may be judged.

A *`p`-rule* is a set `A : Set V`; a history passes it when `p h ∈ A`.  The rule is *sufficient* (relative to `L`)
when every history of `L` that passes it succeeds.  Some `p`-rule decides `G` exactly throughout `L` when
`LawTransport.Descends L p G`; by `LawTransport.descends_iff_fibre` this holds iff `p` *separates* `L ∩ G` from
`L \ G`: no success in `L` shares its `p`-value with a failure in `L`.

* `accepted L G p`: the values no failure in `L` takes.
* `accepted_sufficient`, `sufficient_iff_subset`: it is sufficient, and a rule is sufficient iff it is contained in
  it, so it is the weakest sufficient rule.
* `not_mem_accepted`: a single failure in `L` excludes its value.
* `acceptsAll_iff_descends`: it accepts every success in `L` iff `p` separates.
* `passes_eq_iff_descends`, `passes_id`, `passes_indicator`: the passing histories are exactly `L ∩ G` iff `p`
  separates; `p := id` and `p := (· ∈ G)` always separate (renaming the whole).
* `pullback_mono_of_factor`, `pullback_mono_comp`: finer facts never make the weakest rule stricter.
* `exists_sound_clearing_iff_descends`: a sound rule that clears the successes exists iff `p` separates.
* `rule_judges_alike`, `isRule_iff`: a duty is a `p`-rule iff it judges histories with the same record alike.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment

open LawTransport (Descends)

variable {H V W : Type*}

/-- The values of `p` that no failing history of `L` takes. -/
def accepted (L G : Set H) (p : H → V) : Set V := {v | ∀ h ∈ L, p h = v → h ∈ G}

/-- The histories of `L` that pass the weakest sufficient `p`-rule. -/
def passes (L G : Set H) (p : H → V) : Set H := {h | h ∈ L ∧ p h ∈ accepted L G p}

theorem mem_accepted {L G : Set H} {p : H → V} {v : V} :
    v ∈ accepted L G p ↔ ∀ h ∈ L, p h = v → h ∈ G := Iff.rfl

theorem accepted_sufficient (L G : Set H) (p : H → V) :
    ∀ h ∈ L, p h ∈ accepted L G p → h ∈ G :=
  fun h hL hA => hA h hL rfl

/-- With `accepted_sufficient`: every sufficient `p`-rule is contained in `accepted`, the weakest one. -/
theorem sufficient_iff_subset (L G : Set H) (p : H → V) (A : Set V) :
    (∀ h ∈ L, p h ∈ A → h ∈ G) ↔ A ⊆ accepted L G p :=
  ⟨fun hA v hv h hL hpv => hA h hL (hpv ▸ hv),
    fun hA h hL hpA => accepted_sufficient L G p h hL (hA hpA)⟩

theorem not_mem_accepted {L G : Set H} {p : H → V} {h : H} (hL : h ∈ L) (hG : h ∉ G) :
    p h ∉ accepted L G p :=
  fun hA => hG (hA h hL rfl)

/-- So if any `p`-rule decides `G` throughout `L`, the weakest sufficient one does. -/
theorem acceptsAll_iff_descends (L G : Set H) (p : H → V) :
    (∀ h ∈ L ∩ G, p h ∈ accepted L G p) ↔ Descends L p G := by
  rw [LawTransport.descends_iff_fibre]
  constructor
  · intro hacc h hL h' hL' hpp
    exact ⟨fun hG => hacc h ⟨hL, hG⟩ h' hL' hpp.symm, fun hG => hacc h' ⟨hL', hG⟩ h hL hpp⟩
  · rintro hsep h ⟨hL, hG⟩ h' hL' hpp
    exact (hsep h hL h' hL' hpp.symm).1 hG

theorem passes_subset (L G : Set H) (p : H → V) : passes L G p ⊆ L ∩ G :=
  fun h ⟨hL, hA⟩ => ⟨hL, accepted_sufficient L G p h hL hA⟩

theorem passes_eq_iff_descends (L G : Set H) (p : H → V) :
    passes L G p = L ∩ G ↔ Descends L p G := by
  rw [← acceptsAll_iff_descends]
  constructor
  · intro he h hh
    rw [← he] at hh
    exact hh.2
  · intro hacc
    exact Set.Subset.antisymm (passes_subset L G p) fun h hh => ⟨hh.1, hacc h hh⟩

/-- Renaming the whole: judged on the whole history. -/
theorem passes_id (L G : Set H) : passes L G id = L ∩ G :=
  (passes_eq_iff_descends L G id).2 (LawTransport.descends_of_injective L Function.injective_id G)

/-- Renaming the whole: judged on the single fact "the service succeeds". -/
theorem passes_indicator (L G : Set H) : passes L G (fun h => h ∈ G) = L ∩ G := by
  rw [passes_eq_iff_descends, LawTransport.descends_iff_fibre]
  exact fun _ _ _ _ hpp => iff_of_eq hpp

/-- Finer facts never make the weakest rule stricter: `p` is coarser than `q`. -/
theorem pullback_mono_of_factor (L G : Set H) (p : H → V) (q : H → W)
    (hpq : ∀ h h', q h = q h' → p h = p h') :
    p ⁻¹' accepted L G p ⊆ q ⁻¹' accepted L G q := by
  intro h hA h' hL' hq
  exact hA h' hL' (hpq h' h hq)

theorem pullback_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    (f ∘ q) ⁻¹' accepted L G (f ∘ q) ⊆ q ⁻¹' accepted L G q :=
  pullback_mono_of_factor L G (f ∘ q) q fun _ _ hq => by simp [Function.comp, hq]

theorem passes_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    passes L G (f ∘ q) ⊆ passes L G q :=
  fun _ ⟨hL, hA⟩ => ⟨hL, pullback_mono_comp L G q f hA⟩

/-- One new bearer judged on `p`, with the existing duties `L` fixed: the rule `A` is *sound* (`L ∩ {p ∈ A} ⊆ G`) and
*clears* the successes (`p '' (L ∩ G) ⊆ A`).  These are the terms of `Services.Division.division`. -/
theorem exists_sound_clearing_iff (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔
      p '' (L ∩ G) ⊆ accepted L G p := by
  constructor
  · rintro ⟨A, hS, hC⟩
    exact hC.trans ((sufficient_iff_subset L G p A).1 hS)
  · intro h
    exact ⟨accepted L G p, accepted_sufficient L G p, h⟩

theorem exists_sound_clearing_iff_descends (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔ Descends L p G := by
  rw [exists_sound_clearing_iff, ← acceptsAll_iff_descends]
  constructor
  · intro h g hg; exact h ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩; exact h g hg

theorem exists_sound_clearing_iff_no_shared (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔
      ∀ h ∈ L, h ∉ G → ∀ g ∈ L ∩ G, p h ≠ p g := by
  rw [exists_sound_clearing_iff_descends, LawTransport.descends_iff_fibre]
  constructor
  · intro hs h hL hG g ⟨hgL, hgG⟩ he
    exact hG ((hs g hgL h hL he.symm).1 hgG)
  · intro hn g hgL h hL he
    exact ⟨fun hgG => by_contra fun hG => hn h hL hG g ⟨hgL, hgG⟩ he.symm,
      fun hG => by_contra fun hgG => hn g hgL hgG h ⟨hL, hG⟩ he⟩

theorem rule_judges_alike {p : H → V} {h h' : H} (hp : p h = p h') (A : Set V) :
    h ∈ p ⁻¹' A ↔ h' ∈ p ⁻¹' A := by
  simp [Set.mem_preimage, hp]

theorem isRule_iff (p : H → V) (D : Set H) :
    (∃ A : Set V, D = p ⁻¹' A) ↔ ∀ h h', p h = p h' → (h ∈ D ↔ h' ∈ D) := by
  constructor
  · rintro ⟨A, rfl⟩ h h' hp
    exact rule_judges_alike hp A
  · intro hD
    refine ⟨p '' D, Set.Subset.antisymm (fun h hh => ⟨h, hh, rfl⟩) ?_⟩
    rintro h ⟨h', hh', hp⟩
    exact (hD h' h hp).1 hh'

end Cascade.DutyAssignment
