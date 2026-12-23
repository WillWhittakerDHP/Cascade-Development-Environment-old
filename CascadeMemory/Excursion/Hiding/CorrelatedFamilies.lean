import CascadeMemory.Excursion.Hiding.Counterexamples

/-!
# Families of organized wholes and their port records

A whole is made of a context, whose passages avoid every interior, and any number of parts, none of whose
interiors meets the interior or interface of another.  It answers the exact walk questions between vertices
outside every interior as the context with the parts' port traversals does.  So over a family of configurations
the possible joint answers are those of the image of the family in the pairs of a context and a tuple of port
records; no separate family for each part is formed.  A context common to all the configurations may be left out of the
image; one that varies must be carried with the port records, which alone do not determine the answers.  For bounded routes, when one part of positive
passages varies behind a fixed interface, a subfamily that dominates every member already gives each possible
positive answer, and one that every member dominates gives each possible negative answer.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.CorrelatedFamilies

open Cascade.Excursion Cascade.Answer Passage Interfaces Counterexamples

variable {V ι : Type}

/-- The passages of a context and of all the parts of a family. -/
def whole (C : WRel V) (P : ι → WRel V) : WRel V := union C fun j x y => ∃ i, P i j x y

section Plug
variable {C : WRel V} {P : ι → WRel V} {In Face : ι → V → Prop}

private theorem plug_family_invariant (hP : ∀ i, PartOf (P i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) {k : ℕ} {a c : V}
    (w : WSteps (whole C P) k a c) (hc : ∀ i, ¬ In i c) :
    ((∀ i, ¬ In i a) → WSteps (whole C fun i => Trav (P i) (Face i)) k a c) ∧
      ∀ i, In i a → ∃ f j r, k = j + r ∧ Face i f ∧ WSteps (P i) j a f ∧
        WSteps (whole C fun i => Trav (P i) (Face i)) r f c := by
  have out : ∀ {i m}, Face i m → ¬ In i m → ∀ j, ¬ In j m := fun {i m} hf hm j => by
    by_cases h : i = j
    · exact h ▸ hm
    · exact hsep i j h m (.inr hf)
  induction w with
  | nil a => exact ⟨fun _ => .nil a, fun i h => absurd h (hc i)⟩
  | @cons j k a m b hf w ih =>
    obtain ⟨ih1, ih2⟩ := ih hc
    constructor
    · intro ha
      rcases hf with hf | ⟨i, hf⟩
      · exact .cons (.inl hf) (ih1 fun i => (hC i j a m hf).2)
      · have hfa := (hP i j a m hf).1.resolve_left (ha i)
        by_cases hm : In i m
        · obtain ⟨f, j', r, rfl, hff, ws, rest⟩ := ih2 i hm
          rw [← Nat.add_assoc]
          exact .cons (.inr ⟨i, hfa, hff, j, m, j', rfl, hf, ws⟩) rest
        · have hfm := (hP i j a m hf).2.resolve_left hm
          exact .cons (.inr ⟨i, hfa, hfm, j, m, 0, rfl, hf, .nil m⟩) (ih1 (out hfm hm))
    · intro i ha
      rcases hf with hf | ⟨i', hf⟩
      · exact absurd ha (hC i j a m hf).1
      · obtain rfl : i' = i := by_contra fun h => hsep i' i h a (hP i' j a m hf).1 ha
        by_cases hm : In i' m
        · obtain ⟨f, j', r, rfl, hff, ws, rest⟩ := ih2 i' hm
          exact ⟨f, j + j', r, (Nat.add_assoc ..).symm, hff, .cons hf ws, rest⟩
        · have hfm := (hP i' j a m hf).2.resolve_left hm
          exact ⟨m, j, k, rfl, hfm, single hf, ih1 (out hfm hm)⟩

theorem plug_family (hP : ∀ i, PartOf (P i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) {k : ℕ} {a c : V}
    (ha : ∀ i, ¬ In i a) (hc : ∀ i, ¬ In i c) :
    WSteps (whole C P) k a c ↔ WSteps (whole C fun i => Trav (P i) (Face i)) k a c := by
  refine ⟨fun w => (plug_family_invariant hP hC hsep w hc).1 ha, flatten ?_⟩
  rintro j x y (h | ⟨i, h⟩)
  · exact single (.inl h)
  · exact (trav_walk h).mono fun _ _ _ h => .inr ⟨i, h⟩

/-- The answer here is the whole table of exact walks between exterior vertices, so the joint answers to any
family of questions about them are a function of it. -/
theorem field_whole_eq {Cfg : Type} {Γ : Set Cfg} {C : Cfg → WRel V} {P : Cfg → ι → WRel V}
    (hP : ∀ g ∈ Γ, ∀ i, PartOf (P g i) (In i) (Face i)) (hC : ∀ g ∈ Γ, ∀ i, CtxOf (C g) (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) :
    Field Γ (fun g k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole (C g) (P g)) k a c) =
      Field ((fun g => (C g, fun i => Trav (P g i) (Face i))) '' Γ)
        fun t k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole t.1 t.2) k a c :=
  (Set.image_congr fun g hg => by
    funext k a c; exact propext (plug_family (hP g hg) (hC g hg) hsep a.2 c.2)).trans (Set.image_image ..).symm

end Plug

/-- `RelMinLe C₀ (P i) (P a) Face` says that wherever `C₀` with `P i` joins two ports by a walk of positive length, `C₀` with
`P a` joins them by one no longer; with `C₀ = none` it compares the parts' own port distances. -/
theorem routes_of_dominating {In Face : V → Prop} {C₀ : WRel V} {P : ι → WRel V} {Γ A B : Set ι}
    (hP : ∀ i ∈ Γ, PartOf (P i) In Face) (hpos : ∀ i ∈ Γ, Pos (P i)) (hA : A ⊆ Γ) (hB : B ⊆ Γ)
    (hdomA : ∀ i ∈ Γ, ∃ a ∈ A, RelMinLe C₀ (P i) (P a) Face)
    (hdomB : ∀ i ∈ Γ, ∃ b ∈ B, RelMinLe C₀ (P b) (P i) Face)
    (C : Context In) (hC : Extends C₀ C) {S T : V → Prop} (hS : ∀ a, S a → ¬ In a)
    (hT : ∀ c, T c → ¬ In c) (ℓ : ℕ) :
    ((∃ i ∈ Γ, RouteW (union C.rel (P i)) S T ℓ) ↔ ∃ a ∈ A, RouteW (union C.rel (P a)) S T ℓ) ∧
      ((∃ i ∈ Γ, ¬ RouteW (union C.rel (P i)) S T ℓ) ↔ ∃ b ∈ B, ¬ RouteW (union C.rel (P b)) S T ℓ) := by
  refine ⟨⟨fun ⟨i, hi, r⟩ => ?_, fun ⟨a, ha, r⟩ => ⟨a, hA ha, r⟩⟩,
    ⟨fun ⟨i, hi, r⟩ => ?_, fun ⟨b, hb, r⟩ => ⟨b, hB hb, r⟩⟩⟩
  · obtain ⟨a, ha, h⟩ := hdomA i hi
    exact ⟨a, ha, restricted_sound_dir (hP i hi) (hpos i hi) h C hC hS hT r⟩
  · obtain ⟨b, hb, h⟩ := hdomB i hi
    exact ⟨b, hb, fun r' => r (restricted_sound_dir (hP b (hB hb)) (hpos b (hB hb)) h C hC hS hT r')⟩

end Cascade.Excursion.Hiding.CorrelatedFamilies
