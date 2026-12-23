import CascadeMemory.Histories.Edits.MissingInformation

/-!
# Limits of the statements about missing information

Counterexamples and exact conditions for `Histories/Edits/MissingInformation.lean`.

* The two equivalences about a silent detector hold for the family of all histories.  Under a prior each direction that
  uses it fails: silence can settle "nothing in `S`" without `S ⊆ Cov` (`settles_without_cover`), and `S ∩ Cov = ∅` is
  neither sufficient (`disjoint_not_untested`) nor necessary (`untested_without_disjoint`) for `S` to be left as if
  untested.
* Correcting a supplied law need not reopen (`law_correction_conservative`), and correcting a reply that supplies the
  law need not reach the result (`interpretive_correction_inert`): that the law depends on the reply is necessary for
  this, and not sufficient.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.Limits.MissingInformation

open Cascade.Answer Cascade.Family Cascade.Supply Cascade.Observation

/-! ## Re-admission forgets the withdrawal -/

/-- So "was it ever withdrawn?" is not a function of the status after re-admission.  The equality
`Examples.MissingA1.readmit_withdrawn` of the re-admitted family with one never withdrawn rests on this forgetting. -/
theorem readmit_forgets {O : Type} (o : O) :
    Examples.MissingA1.Status.readmit (Examples.MissingA1.Status.withdrawn o) =
        Examples.MissingA1.Status.readmit (Examples.MissingA1.Status.standing o) ∧
      Examples.MissingA1.Status.withdrawn o ≠ Examples.MissingA1.Status.standing o :=
  ⟨rfl, fun h => by cases h⟩

/-! ## A silent detector under a prior -/

/-- A prior in which an event at `false` occurs only together with one at `true`. -/
def corrPrior : Set (Set Bool) := {h | h = ∅ ∨ h = Set.univ}

theorem corr_silent : corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool) = {∅} := by
  ext h
  simp only [corrPrior, Examples.MissingA2.silentExact, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h2⟩
    · rfl
    · exfalso
      have : true ∈ (Set.univ ∩ ({true} : Set Bool)) := ⟨trivial, rfl⟩
      rw [h2] at this; exact this
  · rintro rfl; exact ⟨Or.inl rfl, Set.empty_inter _⟩

/-- **Under a prior, silence can settle "nothing in `S`" without `S ⊆ Cov`**: necessity in
`Examples.MissingA2.silence_settles_iff` uses that every history is admitted. -/
theorem settles_without_cover :
    (∀ h ∈ corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool),
        ∀ t ∈ ({false} : Set Bool), t ∉ h) ∧
      ¬ ({false} : Set Bool) ⊆ {true} := by
  refine ⟨?_, fun h => by simpa using h (Set.mem_singleton false)⟩
  rw [corr_silent]
  rintro h rfl t - ht
  exact ht

/-- **Under a prior, `S ∩ Cov = ∅` need not leave `S` as if untested**: sufficiency in
`Examples.MissingA2.silent_eq_unperformed_on_iff` uses that every history is admitted. -/
theorem disjoint_not_untested :
    ({false} : Set Bool) ∩ {true} = ∅ ∧
      (· ∩ ({false} : Set Bool)) '' (corrPrior ∩ Examples.MissingA2.silentExact ({true} : Set Bool)) ≠
        (· ∩ ({false} : Set Bool)) '' corrPrior := by
  refine ⟨by ext t; cases t <;> simp, ?_⟩
  rw [corr_silent]
  intro h
  have hm : ({false} : Set Bool) ∈ (· ∩ ({false} : Set Bool)) '' corrPrior :=
    ⟨Set.univ, Or.inr rfl, Set.univ_inter _⟩
  rw [← h] at hm
  obtain ⟨k, hk, hke⟩ := hm
  rw [Set.mem_singleton_iff] at hk
  subst hk
  have hke' : (∅ : Set Bool) ∩ {false} = {false} := hke
  have : false ∈ (∅ : Set Bool) ∩ {false} := by rw [hke']; rfl
  exact this.1

/-- The prior here never has an event in `Cov`. -/
theorem untested_without_disjoint :
    ({true} : Set Bool) ∩ {true} ≠ ∅ ∧
      (· ∩ ({true} : Set Bool)) '' ({∅} ∩ Examples.MissingA2.silentExact ({true} : Set Bool)) =
        (· ∩ ({true} : Set Bool)) '' ({∅} : Set (Set Bool)) := by
  refine ⟨fun h => by simpa using congrArg (true ∈ ·) h, ?_⟩
  congr 1
  ext h
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Examples.MissingA2.silentExact, Set.mem_ofPred_eq]
  constructor
  · exact fun h' => h'.1
  · rintro rfl; exact ⟨rfl, Set.empty_inter _⟩

/-! ## Correcting a law: it need not reopen, and what it does on the joint carrier -/

/-- Two different reading laws with the same preimage of the recorded result. -/
def lawOpt : Bool → Bool → Option Bool
  | false, m => some m
  | true, m => if m then some true else none

/-- **Correcting a supplied law can be conservative**, so `Examples.MissingA3.law_correction_reopens` is an example and
not a general law. -/
theorem law_correction_conservative :
    lawOpt false ≠ lawOpt true ∧
      Conservative (Examples.MissingA3.supplied (Set.univ : Set Bool) lawOpt (some true) false)
        (Examples.MissingA3.supplied (Set.univ : Set Bool) lawOpt (some true) true) id := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun h false, ?_⟩
  show id '' _ = _
  rw [Set.image_id]
  ext m
  cases m <;> simp [Examples.MissingA3.supplied, restrict, lawOpt]

/-- The slice of the joint carrier at law `σ`. -/
def slice {Λ M : Type} (Γ : Set M) (σ : Λ) : Set (Λ × M) :=
  restrict ((Set.univ : Set Λ) ×ˢ Γ) (fun p => p.1 = σ)

/-- The field `Field Γ (read σ)` of one meaning, over a fixed carrier, is the joint field on the slice at `σ`, so the
two representations carry the same fields. -/
theorem field_slice {Λ M A : Type} (Γ : Set M) (read : Λ → M → A) (σ : Λ) :
    Field (slice Γ σ) (fun p => read p.1 p.2) = Field Γ (read σ) := by
  ext a
  simp only [Field.mem_iff, slice, restrict, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨l, m⟩, ⟨hm, rfl⟩, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨(σ, m), ⟨hm, rfl⟩, rfl⟩

/-- **A correction moves from one slice of the joint carrier to another.**  Both slices restrict the pooled family, and
the second reopens relative to the first.  `Cascade.Supply.meaning_change_not_restriction` says this at the level of
fields, through `field_slice`. -/
theorem correction_is_slice_change {Λ M : Type} (Γ : Set M) (hΓ : Γ.Nonempty) (σ σ' : Λ)
    (hne : σ ≠ σ') :
    Restricting ((Set.univ : Set Λ) ×ˢ Γ) (slice Γ σ) id ∧
      Restricting ((Set.univ : Set Λ) ×ˢ Γ) (slice Γ σ') id ∧
      Reopening (slice Γ σ) (slice Γ σ') id := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hp.1
  · rintro _ ⟨p, hp, rfl⟩; exact hp.1
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    have := h ⟨(σ', m), ⟨⟨trivial, hm⟩, rfl⟩, rfl⟩
    exact hne this.2.symm

/-! ## A reply that supplies the law, and a correction that does not reach the result -/

/-- The outcome has the same preimage under the two laws.  `ExactConditions.interp_correction_unchanged_iff_of_content`
gives the exact condition. -/
theorem interpretive_correction_inert :
    (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) false ≠
        (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m) true ∧
      Examples.MissingB1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          ((⟨false, (), some true⟩ : Examples.MissingB1.Occasion Bool Unit (Option Bool)).correct true) =
        Examples.MissingB1.famOccI (Set.univ : Set Bool) (fun _ _ => True)
          (fun (a : Bool) (_ : Unit) (m : Bool) => lawOpt a m)
          (⟨false, (), some true⟩ : Examples.MissingB1.Occasion Bool Unit (Option Bool)) := by
  refine ⟨fun h => by simpa [lawOpt] using congrFun (congrFun h ()) false, ?_⟩
  ext m
  cases m <;> simp [Examples.MissingB1.famOccI, restrict, lawOpt, Examples.MissingB1.Occasion.correct]

end Cascade.Histories.Edits.Limits.MissingInformation
