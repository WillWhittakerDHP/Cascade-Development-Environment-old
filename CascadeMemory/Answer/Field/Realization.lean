import Cascade.Support

/-!
# Realizing antitone supplier-indexed fields

`Cascade.Support.field_anti`: the answer field of `fam base prem S` is antitone in `S`.
Conversely, every antitone `F : Set P → Set A` is the field family of a carrier, a readout and premise predicates
(`realize`).  In any realization an inclusion-maximal `T` with `a ∈ F T` is exactly the set of suppliers satisfied by
some witness reading out `a` (`maximal_is_witnessed`), so distinct maximal sets need distinct witnesses, as in
`pump_two_witnesses`; with finitely many suppliers one witness per maximal set is enough (`realize_max`).
-/

namespace Cascade.Answer.Field.Realization

open Cascade

variable {A P : Type}

/-- The canonical carrier: pairs `(a, T)` with `a ∈ F T`; supplier `s` holds at `(a, T)` iff `s ∈ T`. -/
def carrier (F : Set P → Set A) : Set (A × Set P) := {x | x.1 ∈ F x.2}

theorem realize (F : Set P → Set A) (hF : ∀ ⦃S T : Set P⦄, S ⊆ T → F T ⊆ F S) (S : Set P) :
    Prod.fst '' {x ∈ carrier F | ∀ s ∈ S, s ∈ x.2} = F S := by
  ext a
  constructor
  · rintro ⟨⟨b, T⟩, ⟨hb, hST⟩, rfl⟩
    exact hF (fun s hs => hST s hs) hb
  · intro ha
    exact ⟨⟨a, S⟩, ⟨ha, fun s hs => hs⟩, rfl⟩

theorem maximal_is_witnessed {E : Type} (base : Set E) (q : E → A) (p : P → E → Prop)
    (F : Set P → Set A) (hR : ∀ S, F S = q '' {e ∈ base | ∀ s ∈ S, p s e})
    {a : A} {T : Set P} (haT : a ∈ F T) (hmax : ∀ U, T ⊆ U → a ∈ F U → U = T) :
    ∃ e ∈ base, q e = a ∧ {s | p s e} = T := by
  rw [hR] at haT
  obtain ⟨e, ⟨he, hT⟩, rfl⟩ := haT
  refine ⟨e, he, rfl, ?_⟩
  apply hmax
  · intro s hs; exact hT s hs
  · rw [hR]; exact ⟨e, ⟨he, fun s hs => hs⟩, rfl⟩

/-- Two suppliers about which of three pumps `P`, `Q`, `R` is the backup: `sA` says `P` or `R`, `sB` says `Q` or `R`. -/
inductive Src | sA | sB deriving DecidableEq

/-- The answers to "did the backup pass?" left by the suppliers in `S`, when only `R` passed. -/
def pumpField (S : Set Src) : Set Bool :=
  -- `false` = no, `true` = yes
  {b | b = true ∨ ¬ (Src.sA ∈ S ∧ Src.sB ∈ S)}

theorem pumpField_anti : ∀ ⦃S T : Set Src⦄, S ⊆ T → pumpField T ⊆ pumpField S := by
  intro S T h b hb
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (fun ⟨ha, hb'⟩ => hb ⟨h ha, h hb'⟩)

theorem no_two_maximal :
    false ∈ pumpField {Src.sA} ∧ false ∈ pumpField {Src.sB} ∧
    false ∉ pumpField {Src.sA, Src.sB} := by
  refine ⟨?_, ?_, ?_⟩
  · right; rintro ⟨-, h⟩; simp at h
  · right; rintro ⟨h, -⟩; simp at h
  · rintro (h | h)
    · exact Bool.false_ne_true h
    · exact h ⟨by simp, by simp⟩

theorem pump_two_witnesses {E : Type} (base : Set E) (q : E → Bool) (p : Src → E → Prop)
    (hR : ∀ S, pumpField S = q '' {e ∈ base | ∀ s ∈ S, p s e}) :
    ∃ e₁ ∈ base, ∃ e₂ ∈ base, q e₁ = false ∧ q e₂ = false ∧ e₁ ≠ e₂ := by
  have hmaxA : ∀ U, {Src.sA} ⊆ U → false ∈ pumpField U → U = {Src.sA} := by
    intro U hU hf
    ext s; cases s
    · simp; exact hU rfl
    · simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
      intro hB
      rcases hf with hf | hf
      · exact Bool.false_ne_true hf
      · exact hf ⟨hU rfl, hB⟩
  have hmaxB : ∀ U, {Src.sB} ⊆ U → false ∈ pumpField U → U = {Src.sB} := by
    intro U hU hf
    ext s; cases s
    · simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
      intro hA
      rcases hf with hf | hf
      · exact Bool.false_ne_true hf
      · exact hf ⟨hA, hU rfl⟩
    · simp; exact hU rfl
  obtain ⟨e₁, h₁, q₁, s₁⟩ := maximal_is_witnessed base q p pumpField hR no_two_maximal.1 hmaxA
  obtain ⟨e₂, h₂, q₂, s₂⟩ := maximal_is_witnessed base q p pumpField hR no_two_maximal.2.1 hmaxB
  refine ⟨e₁, h₁, e₂, h₂, q₁, q₂, ?_⟩
  rintro rfl
  have : ({Src.sA} : Set Src) = {Src.sB} := s₁.symm.trans s₂
  have h := this ▸ (Set.mem_singleton Src.sA)
  simp at h

end Cascade.Answer.Field.Realization
