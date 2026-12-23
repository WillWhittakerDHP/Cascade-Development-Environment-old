import CascadeMemory.Supply.RetainedImage.ForcedFields

/-!
# Retained images as reading spaces

An instance `(D, view, S, R)` of `Supply/RetainedImage/Fields.lean` becomes a reading space `sp D view S R` whose
members are pairs (visible value, answer), whose readings are sources, with
* stratum: `v ∈ S`;
* contract at `(v, a)`: the source lies in `D` and in the fibre over `v`;
* constraints at `(v, a)` under `m`: `a ∈ R m`;
* answer at `(v, a)`: `a`.

Possible and forced answers are those of the instance (`possible_iff`, and `forced_iff` when `S ⊆ view '' D`). If `M`
is nonempty, every output of a source family in `D` with image `S` is the field of a relative reading
(`output_is_field`); the field of a relative reading need not be such an output (`T2_field_not_output`).

An `example` derives `Cascade.Supply.RetainedImage.fixed_image_exact_iff` from
`Cascade.Answer.Readings.Space.invariant_iff`; the `example` in `ForcedFields` derives the second from the first.
-/

set_option autoImplicit false

namespace Cascade.Supply.RetainedImage.ReadingSpaceTranslation
open Cascade.Answer.Readings
variable {M V A : Type}

/-- The reading space of `(D, view, S, R)`. -/
def sp (D : Set M) (view : M → V) (S : Set V) (R : M → Set A) : Space (V × A) M A where
  base := fun p => p.1 ∈ S
  within := fun p m => m ∈ D ∧ view m = p.1
  cons := fun p m => p.2 ∈ R m
  ans := fun p _ => p.2

section
variable (D : Set M) (view : M → V) (S : Set V) (R : M → Set A)

theorem possible_iff (a : A) :
    (sp D view S R).Possible a ↔ ∃ m ∈ D, view m ∈ S ∧ a ∈ R m := by
  constructor
  · rintro ⟨⟨v, b⟩, hv, m, ⟨hm, hmv⟩, hc, rfl⟩
    exact ⟨m, hm, hmv ▸ hv, hc⟩
  · rintro ⟨m, hm, hv, ha⟩
    exact ⟨(view m, a), hv, m, ⟨hm, rfl⟩, ha, rfl⟩

theorem forced_iff (feasible : S ⊆ view '' D) (a : A) :
    (sp D view S R).Forced a ↔ ∃ v ∈ S, ∀ n ∈ D, view n = v → a ∈ R n := by
  constructor
  · rintro ⟨⟨v, b⟩, hv, h⟩
    obtain ⟨m0, hm0, e0⟩ := feasible hv
    have hb : b = a := (h m0 ⟨hm0, e0⟩).2
    subst hb
    exact ⟨v, hv, fun n hn e => (h n ⟨hn, e⟩).1⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨(v, a), hv, fun m ⟨hm, e⟩ => ⟨h m hm e, rfl⟩⟩

open Classical in
theorem output_is_field {G : Set M} (hG : G ⊆ D) (pG : view '' G = S) (m₀ : M) :
    ∃ N : V × A → M, (sp D view S R).Relative N ∧
      (sp D view S R).field N = Sufficiency.PointDetermination.ext R G := by
  have cover : ∀ v ∈ S, ∃ m ∈ G, view m = v := by
    intro v hv
    obtain ⟨m, hm, e⟩ := (show v ∈ view '' G from pG ▸ hv)
    exact ⟨m, hm, e⟩
  let N : V × A → M := fun p =>
    if h : ∃ m ∈ G, view m = p.1 ∧ p.2 ∈ R m then Classical.choose h
    else if h' : ∃ m ∈ G, view m = p.1 then Classical.choose h' else m₀
  have inG : ∀ p : V × A, p.1 ∈ S → N p ∈ G ∧ view (N p) = p.1 := by
    intro p hp
    by_cases h : ∃ m ∈ G, view m = p.1 ∧ p.2 ∈ R m
    · have e : N p = Classical.choose h := by simp [N, h]
      rw [e]
      obtain ⟨h1, h2, -⟩ := Classical.choose_spec h
      exact ⟨h1, h2⟩
    · have h' : ∃ m ∈ G, view m = p.1 := cover p.1 hp
      have e : N p = Classical.choose h' := by simp [N, h, h']
      rw [e]
      exact Classical.choose_spec h'
  refine ⟨N, fun p hp => ⟨hG (inG p hp).1, (inG p hp).2⟩, ?_⟩
  ext a
  rw [Space.field_mem_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hv, hc, rfl⟩
    exact ⟨N (v, b), (inG (v, b) hv).1, hc⟩
  · rintro ⟨m, hm, ha⟩
    have hv : view m ∈ S := pG ▸ Set.mem_image_of_mem view hm
    have h : ∃ m' ∈ G, view m' = (view m, a).1 ∧ (view m, a).2 ∈ R m' := ⟨m, hm, rfl, ha⟩
    have e : N (view m, a) = Classical.choose h := by simp [N, h]
    refine ⟨(view m, a), hv, ?_, rfl⟩
    show a ∈ R (N (view m, a))
    rw [e]
    exact (Classical.choose_spec h).2.2

theorem field_mem_iff_output {N : V × A → M} (hN : (sp D view S R).Relative N) (a : A) :
    let G : Set M := {m | ∃ v ∈ S, m = N (v, a)}
    G ⊆ D ∧ view '' G = S ∧ (a ∈ (sp D view S R).field N ↔ a ∈ Sufficiency.PointDetermination.ext R G) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · rintro m ⟨v, hv, rfl⟩
    exact (hN (v, a) hv).1
  · ext v
    constructor
    · rintro ⟨m, ⟨w, hw, rfl⟩, rfl⟩
      rw [(hN (w, a) hw).2]
      exact hw
    · intro hv
      exact ⟨N (v, a), ⟨v, hv, rfl⟩, (hN (v, a) hv).2⟩
  · rw [Space.field_mem_iff]
    constructor
    · rintro ⟨⟨v, b⟩, hv, hc, rfl⟩
      exact ⟨N (v, b), ⟨v, hv, rfl⟩, hc⟩
    · rintro ⟨m, ⟨v, hv, rfl⟩, ha⟩
      exact ⟨(v, a), hv, ha, rfl⟩

/-- A second proof of `Cascade.Supply.RetainedImage.fixed_image_exact_iff`, from `Space.invariant_iff`. -/
example (feasible : S ⊆ view '' D) :
    (∀ G ⊆ D, ∀ H ⊆ D, view '' G = S → view '' H = S →
      Sufficiency.PointDetermination.ext R G = Sufficiency.PointDetermination.ext R H) ↔
      ∀ m ∈ D, view m ∈ S → ∀ a ∈ R m, ∃ v ∈ S, ∀ n ∈ D, view n = v → a ∈ R n := by
  by_cases hM : Nonempty M
  swap
  · -- No sources: every source family is empty and the right side is vacuous.
    constructor
    · intro _ m; exact absurd ⟨m⟩ hM
    · intro _ G _ H _ _ _
      ext a
      constructor
      · rintro ⟨m, -⟩; exact absurd ⟨m⟩ hM
      · rintro ⟨m, -⟩; exact absurd ⟨m⟩ hM
  obtain ⟨m₀⟩ := hM
  have rhs : (∀ m ∈ D, view m ∈ S → ∀ a ∈ R m, ∃ v ∈ S, ∀ n ∈ D, view n = v → a ∈ R n) ↔
      ∀ a, (sp D view S R).Possible a → (sp D view S R).Forced a := by
    constructor
    · intro h a hp
      obtain ⟨m, hm, hv, ha⟩ := (possible_iff D view S R a).1 hp
      exact (ReadingSpaceTranslation.forced_iff D view S R feasible a).2 (h m hm hv a ha)
    · intro h m hm hv a ha
      exact (ReadingSpaceTranslation.forced_iff D view S R feasible a).1
        (h a ((possible_iff D view S R a).2 ⟨m, hm, hv, ha⟩))
  rw [rhs, ← Space.invariant_iff]
  constructor
  · intro same N N' hN hN'
    ext a
    obtain ⟨g1, p1, e1⟩ := field_mem_iff_output D view S R hN a
    obtain ⟨g2, p2, e2⟩ := field_mem_iff_output D view S R hN' a
    rw [e1, e2, same _ g1 _ g2 p1 p2]
  · intro hi G hG H hH pG pH
    obtain ⟨N, hN, eN⟩ := output_is_field D view S R hG pG m₀
    obtain ⟨N', hN', eN'⟩ := output_is_field D view S R hH pH m₀
    rw [← eN, ← eN', hi N N' hN hN']

end

theorem T2_field_not_output :
    let v : Bool → Unit := fun _ => ()
    let R : Bool → Set Bool := fun b => {b}
    (sp Set.univ v Set.univ R).Relative (fun p => !p.2) ∧
      (sp Set.univ v Set.univ R).field (fun p => !p.2) = ∅ ∧
      ¬ ∃ G : Set Bool, v '' G = Set.univ ∧ Sufficiency.PointDetermination.ext R G = ∅ := by
  intro v R
  refine ⟨fun _ _ => ⟨trivial, rfl⟩, ?_, RetainedImage.forced_lower_unattained.2⟩
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨⟨u, b⟩, -, hc, -⟩ := (sp Set.univ v Set.univ R).field_mem_iff.mp h
  cases b <;> simp [sp, R] at hc

end Cascade.Supply.RetainedImage.ReadingSpaceTranslation
