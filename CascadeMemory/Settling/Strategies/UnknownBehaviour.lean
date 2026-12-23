import CascadeMemory.Settling.Strategies.Settleability

/-!
# Settling a question with an instrument of unknown behaviour

A situation is a case together with the behaviour of an instrument, and calibration tests read something about the
behaviour alone, possibly without determining it.  When the cases have no common acceptable response, the instrument may
be read first: `n + 1` readings settle the question iff, whatever the instrument reads, `n` calibration readings settle it
on the situations that give that reading.
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X E Y ι O : Type}

theorem settleable_of_insert_constant {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {j : ι} {o : O} :
    ∀ {n : ℕ} {Γ : Set X}, (∀ x ∈ Γ, t j x = o) → Settleable R t (insert j A) n Γ → Settleable R t A n Γ
  | 0, _, _, h => (settleable_zero_iff ..).2 ((settleable_zero_iff ..).1 h)
  | n + 1, Γ, hj, h => by
    obtain h | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_succ_iff ..).2 (.inl h)
    · exact settleable_mono (Γ := cell t Γ i o) R t subset_rfl n.le_succ (fun x hx => ⟨hx, hj x hx⟩)
        (settleable_of_insert_constant (fun x hx => hj x hx.1) (h o))
    · exact (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o' => settleable_of_insert_constant (fun x hx => hj x hx.1) (h o')⟩)

theorem settleable_unknown_behaviour_iff {R : X → Y → Prop} {t : ι → X × E → O} {K : Set ι} {j : ι} {Γ : Set X}
    (hK : ∀ i ∈ K, ∃ c : E → O, ∀ s, t i s = c s.2) (hΓ : Γ ∉ mentionSome R) {n : ℕ} {B : Set E} :
    Settleable (fun s => R s.1) t (insert j K) (n + 1) (Γ ×ˢ B) ↔
      ∀ o, Settleable (fun s => R s.1) t K n (cell t (Γ ×ˢ B) j o) := by
  refine ⟨fun h => ?_, fun h => (settleable_succ_iff ..).2
    (.inr ⟨j, .inl rfl, fun o => settleable_mono _ t (Set.subset_insert j K) le_rfl subset_rfl (h o)⟩)⟩
  induction n generalizing B with
  | zero =>
    intro o
    obtain ⟨y, hy⟩ | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_zero_iff ..).2 ⟨y, fun s hs => hy s hs.1⟩
    · exact settleable_of_insert_constant (fun s hs => hs.2) (h o)
    · obtain ⟨c, hc⟩ := hK i hi
      obtain ⟨y, -⟩ := (settleable_zero_iff ..).1 (h o)
      refine (settleable_zero_iff ..).2 ⟨y, fun s hs => (hΓ ?_).elim⟩
      obtain ⟨z, hz⟩ := (settleable_zero_iff ..).1 (h (c s.2))
      exact ⟨z, fun x hx => hz (x, s.2) ⟨⟨hx, hs.1.2⟩, hc _⟩⟩
  | succ n ih =>
    intro o
    obtain ⟨y, hy⟩ | ⟨i, rfl | hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact (settleable_succ_iff ..).2 (.inl ⟨y, fun s hs => hy s hs.1⟩)
    · exact settleable_of_insert_constant (fun s hs => hs.2) (h o)
    · obtain ⟨c, hc⟩ := hK i hi
      refine (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o' => ?_⟩)
      have e : cell t (Γ ×ˢ B) i o' = Γ ×ˢ {e | e ∈ B ∧ c e = o'} := by
        ext s; simp [cell, hc, and_assoc]
      refine settleable_mono _ t subset_rfl le_rfl ?_ (ih (e ▸ h o') o)
      exact e ▸ fun s hs => ⟨⟨hs.1.1, hs.2⟩, hs.1.2⟩

end Cascade.Settling
