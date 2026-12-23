import CascadeMemory.Inquiry.WarrantedDates.ObservableForgetting

/-!
# Learnings that need only meet the withdrawal-compatible family

A learning may exclude every retained history and still be compatible with the record from which a
report has been withdrawn.  Over such learnings the report is never needed exactly when every
withdrawal-compatible history whose cell is good satisfies the condition; for unrestricted
learnings, exactly when every history admitted only by the withdrawal satisfies it.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates.ObservableForgetting

variable {Η T α : Type*}

theorem never_needed_of_meets_withdrawn_iff (HK HKr : Set Η) (O : Η → α) (C : Η → T → Prop)
    (t : T) :
    (∀ A : Set α, (HKr ∩ O ⁻¹' A).Nonempty →
        t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      ∀ h' ∈ HKr, LawTransport.must HK O {h | C h t} (O h') → C h' t := by
  constructor
  · intro H h' h'r hg
    by_contra hC
    exact H {O h'} ⟨h', h'r, rfl⟩ ⟨fun h hh => hg h hh.1 hh.2, fun hw => hC (hw h' ⟨h'r, rfl⟩)⟩
  · rintro H A - ⟨hw, hnw⟩
    refine hnw fun h' hh' => H h' hh'.1 fun h hK he => hw h ⟨hK, ?_⟩
    rw [Set.mem_preimage, he]
    exact hh'.2

theorem never_needed_of_nonempty_withdrawn_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) :
    (∀ L : Set Η, (HKr ∩ L).Nonempty → ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ t ∈ T', ∀ h' ∈ HKr \ HK, C h' t := by
  have key := fun t => never_needed_of_meets_withdrawn_iff HK HKr id C t
  simp only [Set.preimage_id] at key
  constructor
  · rintro H t ht h' ⟨h'r, h'K⟩
    exact (key t).1 (fun L hL => H L hL t ht) h' h'r fun h hK he => absurd ((show h = h' from he) ▸ hK) h'K
  · intro H L hL t ht
    refine (key t).2 (fun h' h'r hg => ?_) L hL
    by_cases h'K : h' ∈ HK
    · exact hg h' h'K rfl
    · exact H t ht h' ⟨h'r, h'K⟩

end Cascade.Inquiry.WarrantedDates.ObservableForgetting
