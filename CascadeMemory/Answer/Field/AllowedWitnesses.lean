import CascadeMemory.Answer.Field.FormabilityDomains

/-!
# Realizing a field by witnesses of a given kind

`field_anti_converse` realizes every antitone field by some type of witnesses.  When the witnesses have to come from a
class `L` with a fixed reading and fixed premises, a field `F` is realized iff it is antitone and each answer in `F S`
is read at a member of `L` that satisfies `S` and whose answer stays in `F` at all the premises the member satisfies
(`exists_base_subset_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Realization

theorem exists_base_subset_iff {A P M : Type} (L : Set M) (prem : P → M → Prop) (q : M → A) (F : Set P → Set A) :
    (∃ base ⊆ L, ∀ S, Answer.Field (Support.fam base prem S) q = F S) ↔
      Antitone F ∧ ∀ S, ∀ a ∈ F S, ∃ m ∈ L, q m = a ∧ S ⊆ {s | prem s m} ∧ a ∈ F {s | prem s m} := by
  constructor
  · rintro ⟨base, hL, h⟩
    refine ⟨fun S T hST => by rw [← h S, ← h T]; exact Support.field_anti hST, fun S a ha => ?_⟩
    rw [← h S] at ha
    obtain ⟨m, ⟨hm, hS⟩, rfl⟩ := ha
    exact ⟨m, hL hm, rfl, hS, h _ ▸ ⟨m, ⟨hm, fun _ hs => hs⟩, rfl⟩⟩
  · rintro ⟨hF, h⟩
    refine ⟨{m ∈ L | q m ∈ F {s | prem s m}}, fun _ hm => hm.1, fun S => Set.ext fun a => ⟨?_, fun ha => ?_⟩⟩
    · rintro ⟨m, ⟨hm, hS⟩, rfl⟩
      exact hF (show S ⊆ {s | prem s m} from hS) hm.2
    · obtain ⟨m, hm, rfl, hS, ha⟩ := h S a ha
      exact ⟨m, ⟨⟨hm, ha⟩, hS⟩, rfl⟩

end Cascade.Answer.Field.Realization
