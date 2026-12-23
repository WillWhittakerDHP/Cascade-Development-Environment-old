import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Resolution

/-!
# The families left open by a report of possible answers

A question over a catalogue of premises has, at each retained set, its possible answers.  Fix them at some retained sets.
If any question has them, the families of sets that warrant one answer `a` form an interval class
(`warranting_reported_eq_interval`).  The lower end holds more than the sets above a run where `a` is the only possible
answer: a set is there as soon as each other answer is excluded by some run below it.
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Family.UpperSets.Boundary (Interval)
open Cascade.Support (fam_anti)
open Withdrawal (Warranting isUpperSet_warranting)

variable {A P : Type}

/-- The families of sets warranting `a`, for the questions whose possible answers at each `R ∈ 𝓡` are `ρ R`. -/
def ReportedFamilies (𝓡 : Set (Set P)) (ρ : Set P → Set A) (a : A) : Set (Set (Set P)) :=
  {V | ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
    (∀ R ∈ 𝓡, q '' Support.fam base prem R = ρ R) ∧ Warranting (fun m b => q m = b) base prem a = V}

theorem warranting_reported_eq_interval {𝓡 : Set (Set P)} {ρ : Set P → Set A} {a : A}
    (h : (ReportedFamilies 𝓡 ρ a).Nonempty) :
    ReportedFamilies 𝓡 ρ a =
      Interval {K | ∀ x ≠ a, ∃ R ∈ 𝓡, R ⊆ K ∧ x ∉ ρ R} {K | ∀ R ∈ 𝓡, K ⊆ R → ρ R ⊆ {a}} := by
  have hanti : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ⊆ R' → ρ R' ⊆ ρ R := by
    obtain ⟨_, M, base, prem, q, hρ, -⟩ := h
    intro R hR R' hR' hle
    rw [← hρ R hR, ← hρ R' hR']
    exact Set.image_mono (fam_anti hle)
  ext V
  constructor
  · rintro ⟨M, base, prem, q, hρ, rfl⟩
    refine ⟨isUpperSet_warranting _, fun K hK m hm => ?_, fun K hK R hR hle => ?_⟩
    · by_contra hne
      obtain ⟨R, hR, hle, hx⟩ := hK (q m) hne
      exact hx (hρ R hR ▸ ⟨m, fam_anti hle hm, rfl⟩)
    · rw [← hρ R hR]
      rintro _ ⟨m, hm, rfl⟩
      exact hK m (fam_anti hle hm)
  · rintro ⟨hV, hL, hH⟩
    refine ⟨Set P × A, {m | (∀ R ∈ 𝓡, R ⊆ m.1 → m.2 ∈ ρ R) ∧ (m.1 ∈ V → m.2 = a)}, fun p m => p ∈ m.1, Prod.snd,
      fun R hR => Set.ext fun x => ⟨?_, fun hx => ?_⟩, Set.ext fun K => ⟨fun hK => ?_, fun hK m hm => ?_⟩⟩
    · rintro ⟨m, hm, rfl⟩
      exact hm.1.1 R hR fun p hp => hm.2 p hp
    · exact ⟨(R, x), ⟨⟨fun R' hR' hle => hanti R' hR' R hR hle hx, fun hRV => hH hRV R hR subset_rfl hx⟩,
        fun _ hp => hp⟩, rfl⟩
    · by_contra hKV
      have hn : ¬ ∀ x ≠ a, ∃ R ∈ 𝓡, R ⊆ K ∧ x ∉ ρ R := fun h => hKV (hL h)
      push Not at hn
      obtain ⟨x, hx, hR⟩ := hn
      exact hx (hK (K, x) ⟨⟨hR, fun h => absurd h hKV⟩, fun _ hp => hp⟩)
    · exact hm.1.2 (hV (fun p hp => hm.2 p hp) hK)

end Cascade.Support.Comparisons
