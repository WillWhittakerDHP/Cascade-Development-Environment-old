import CascadeMemory.Answer.Field.CreativeSupplyFields

/-!
# Replacing an answer by *uninterpreted*

When the last supplier of a meaning is withdrawn, the field may pass from one answer to *uninterpreted* alone.  Under
a supply that creates meanings this happens exactly when there is a case, no case has a meaning without the supplier,
and with it every case has a meaning and gives that answer.  So no case that gave the answer survives.  It rests on the convention that a case with no meaning reads *uninterpreted*: if such a
case contributes nothing, no value, *uninterpreted* included, appears by withdrawal.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.CreativeSupply

variable {P X M B : Type}

theorem replacement_iff (r : X → M → B) (avail : Set P → X → Set M) (S T : Set P) (b : B) :
    suppliedField r avail S = {none} ∧ suppliedField r avail T = {some b} ↔
      Nonempty X ∧ (∀ x, avail S x = ∅) ∧ ∀ x, (avail T x).Nonempty ∧ ∀ m ∈ avail T x, r x m = b := by
  constructor
  · rintro ⟨hS, hT⟩
    obtain ⟨x, -⟩ : none ∈ suppliedField r avail S := hS ▸ rfl
    refine ⟨⟨x⟩, fun x => ?_, fun x => ⟨?_, fun m hm => ?_⟩⟩
    · by_contra h
      obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.2 h
      have : some (r x m) ∈ suppliedField r avail S := ⟨x, .inl ⟨m, hm, rfl⟩⟩
      simp [hS] at this
    · by_contra h
      have : none ∈ suppliedField r avail T := ⟨x, .inr ⟨Set.not_nonempty_iff_eq_empty.1 h, rfl⟩⟩
      simp [hT] at this
    · have : some (r x m) ∈ suppliedField r avail T := ⟨x, .inl ⟨m, hm, rfl⟩⟩
      simpa [hT] using this
  · rintro ⟨⟨x₀⟩, hS, hT⟩
    constructor
    · ext o; simp [suppliedField, hS, Nonempty.intro x₀]
    · ext o
      constructor
      · rintro ⟨x, ⟨m, hm, rfl⟩ | ⟨he, -⟩⟩
        exacts [congrArg some ((hT x).2 m hm), absurd he (hT x).1.ne_empty]
      · rintro rfl
        obtain ⟨m, hm⟩ := (hT x₀).1
        exact ⟨x₀, .inl ⟨m, hm, by rw [(hT x₀).2 m hm]⟩⟩

/-- Without the convention, a growing supply never passes from the field `{u}` at the smaller supply to `{b}` at the
larger, for `u` different from `b`. -/
theorem no_replacement_without_convention (r : X → M → B) {avail : Set P → X → Set M} (hm : Monotone avail)
    {S T : Set P} (h : S ⊆ T) {u b : B} (hu : u ≠ b) :
    ¬ ({v | ∃ x, ∃ m ∈ avail S x, r x m = v} = {u} ∧ {v | ∃ x, ∃ m ∈ avail T x, r x m = v} = {b}) := by
  rintro ⟨hS, hT⟩
  obtain ⟨x, m, hx, e⟩ : u ∈ {v | ∃ x, ∃ m ∈ avail S x, r x m = v} := hS ▸ rfl
  exact hu (hT.subset ⟨x, m, hm h x hx, e⟩)

end Cascade.Answer.Field.CreativeSupply
