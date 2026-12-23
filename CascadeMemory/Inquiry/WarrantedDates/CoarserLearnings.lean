import CascadeMemory.Inquiry.WarrantedDates.Forgetting
import CascadeMemory.Inquiry.WarrantedDates.ObservableForgetting

/-!
# Forgetting under finer and coarser observations

If a report is never needed after any consistent learning about `O`, it is never needed after
one about an observation that `O` determines.  For an observation separating all the histories in
play, the criterion is the pair condition over arbitrary learnings.  The converse of the first
fails, even for two observations that both settle the judged condition at every history: what is
safe to forget is not determined by which histories are resolved.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates.ObservableForgetting

open WarrantedDates

variable {Η T α β : Type*}

theorem never_needed_of_coarser {HK HKr : Set Η} {O : Η → α} {O' : Η → β} {C : Η → T → Prop}
    {t : T} (hf : ∀ h₁ ∈ HK ∪ HKr, ∀ h₂ ∈ HK ∪ HKr, O h₁ = O h₂ → O' h₁ = O' h₂)
    (hO : ∀ A : Set α, (HK ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C)
    (A : Set β) (hA : (HK ∩ O' ⁻¹' A).Nonempty) :
    t ∉ needed (HK ∩ O' ⁻¹' A) (HKr ∩ O' ⁻¹' A) C := by
  have key : ∀ F ⊆ HK ∪ HKr, F ∩ O ⁻¹' (O '' ((HK ∪ HKr) ∩ O' ⁻¹' A)) = F ∩ O' ⁻¹' A := by
    intro F hF
    ext h
    refine and_congr_right fun hh => ⟨?_, fun hA => ⟨h, ⟨hF hh, hA⟩, rfl⟩⟩
    rintro ⟨k, ⟨hk, hkA⟩, he⟩
    rw [Set.mem_preimage, ← hf k hk h (hF hh) he]
    exact hkA
  have := hO (O '' ((HK ∪ HKr) ∩ O' ⁻¹' A))
  rw [key _ Set.subset_union_left, key _ Set.subset_union_right] at this
  exact this hA

theorem never_needed_iff_of_injOn {HK HKr : Set Η} {O : Η → α} (hO : Set.InjOn O (HK ∪ HKr))
    (C : Η → T → Prop) (t : T) :
    (∀ A : Set α, (HK ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      (∀ h ∈ HK, ¬ C h t) ∨ ∀ h' ∈ HKr \ HK, C h' t := by
  have h := Forgetting.never_needed_consistent_iff HK HKr C {t}
  simp only [Set.mem_singleton_iff, forall_eq] at h
  rw [← h]
  refine ⟨fun hs L => ?_, fun hs A => hs _⟩
  exact never_needed_of_coarser (O' := id) (fun _ h₁ _ h₂ he => hO h₁ h₂ he) hs L

/-- Retained histories `0, 1`, history `2` admitted by withdrawal, condition `h = 1`.  Reading the
history exactly and reading only whether the condition holds both settle the condition everywhere;
the report is safe to forget under the second reading and not under the first. -/
theorem same_resolution_different_forgetting :
    let HK : Set (Fin 3) := {0, 1}
    let HKr : Set (Fin 3) := Set.univ
    let C : Fin 3 → Unit → Prop := fun h _ => h = 1
    let O' : Fin 3 → Prop := fun h => h = 1
    resolvedBy HKr id (C · ()) = HKr ∧ resolvedBy HKr O' (C · ()) = HKr ∧
      (∀ A : Set Prop, (HK ∩ O' ⁻¹' A).Nonempty →
        () ∉ needed (HK ∩ O' ⁻¹' A) (HKr ∩ O' ⁻¹' A) C) ∧
      ¬ ∀ A : Set (Fin 3), (HK ∩ id ⁻¹' A).Nonempty →
        () ∉ needed (HK ∩ id ⁻¹' A) (HKr ∩ id ⁻¹' A) C := by
  intro HK HKr C O'
  refine ⟨resolvedBy_of_factor HKr id (· = 1), resolvedBy_of_factor HKr O' id, ?_, ?_⟩
  · rw [observable_never_needed_iff]
    refine Or.inr fun h' _ hg => ?_
    by_contra hne
    have : (0 : Fin 3) = 1 :=
      hg 0 (by simp [HK]) (propext ⟨fun h => absurd h (by decide), fun h => absurd h hne⟩)
    exact absurd this (by decide)
  · rw [never_needed_iff_of_injOn (Set.injOn_id _)]
    rintro (h | h)
    · exact h 1 (by simp [HK]) rfl
    · exact absurd (h 2 (by simp [HK, HKr])) (by simp [C])

end Cascade.Inquiry.WarrantedDates.ObservableForgetting
