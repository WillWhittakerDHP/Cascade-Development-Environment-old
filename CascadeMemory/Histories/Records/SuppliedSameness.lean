import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import CascadeMemory.Histories.Records.Alignments

/-!
# What supplying sameness of occurrences adds to a record

An alignment supplies equalities.  It already forces those of its least difunctional extension, and adding them changes
nothing (`satAligned_closure`); so a sparse list of positive equalities is not inconsistent for want of a
forced pair, while an explicit disequality on one is.  This concerns equalities only: it is not a law for a relation
of possible counterparts, whose related names may denote different occurrences (`counterparts_not_equal`).

Replacing two names by one adds exactly that they denote one occurrence (`sat_rename_iff`).  One token for "something
not on the list", used in two entries, therefore settles that it was the same thing both times.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Cascade.Assembly.Surgery.DifunctionalReplacement (Closure closure_least)

variable {H N N' N₁ N₂ O : Type}

theorem forall_closure_iff {ρ : N₁ → N₂ → Prop} {w₁ : N₁ → O} {w₂ : N₂ → O} :
    (∀ n m, Closure ρ n m → w₁ n = w₂ m) ↔ ∀ n m, ρ n m → w₁ n = w₂ m :=
  ⟨fun h n m hρ => h n m (.base hρ),
    fun h _ _ => closure_least (D := fun n m => w₁ n = w₂ m) (fun _ _ _ _ a b c => a.trans (b.symm.trans c)) h⟩

theorem satAligned_closure (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (h : H) :
    SatAligned (Closure ρ) R₁ R₂ h ↔ SatAligned ρ R₁ R₂ h := by
  simp only [SatAligned, forall_closure_iff]

/-- Three edges of a square.  Read as equalities they force the fourth; if each name only has some related counterpart
with its value, a related pair can still differ. -/
theorem counterparts_not_equal :
    let ρ : Bool → Bool → Prop := fun n m => n = true → m = true
    ¬ ρ true false ∧ (∀ w₁ w₂ : Bool → O, (∀ n m, ρ n m → w₁ n = w₂ m) → w₁ true = w₂ false) ∧
      ∃ w₁ w₂ : Bool → Bool, (∀ n, ∃ m, ρ n m ∧ w₁ n = w₂ m) ∧ (∀ m, ∃ n, ρ n m ∧ w₁ n = w₂ m) ∧
        ∃ n m, ρ n m ∧ w₁ n ≠ w₂ m :=
  ⟨by decide, fun w₁ w₂ h => (h true true id).trans ((h false true (by decide)).symm.trans (h false false id)),
    id, id, by decide, by decide, by decide⟩

theorem sat_rename_iff [Nonempty O] (f : N → N') (cs : List (Clause H N O)) (h : H) :
    Sat (cs.map fun c h w => c h (w ∘ f)) h ↔ ∃ w, (∀ c ∈ cs, c h w) ∧ ∀ n m, f n = f m → w n = w m := by
  simp only [Sat, List.forall_mem_map]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w ∘ f, hw, fun n m e => congrArg w e⟩
  · rintro ⟨w, hw, hf⟩
    exact ⟨Function.extend f w fun _ => Classical.arbitrary O, by
      rwa [show Function.extend f w _ ∘ f = w from funext fun n => Function.FactorsThrough.extend_apply hf _ n]⟩

/-- Three branches, none on the list, pass at most one unit each in an interval; one unit was passed in the first
interval and two in the second.  "Something not listed passed some", said of each interval, holds of the history in
which no branch passed any in both, and fails of it once both entries use one name. -/
theorem shared_outsider_separates :
    let R : List (Clause (Fin 2 → Fin 3 → ℕ) (Fin 2) (Fin 3)) := [fun h w => 0 < h 0 (w 0), fun h w => 0 < h 1 (w 1)]
    let h := ![![1, 0, 0], ![0, 1, 1]]
    Sat R h ∧ ¬ Sat (R.map fun c h (w : Unit → Fin 3) => c h (w ∘ fun _ => ())) h := by
  refine ⟨⟨![0, 1], by simp⟩, ?_⟩
  rw [sat_rename_iff]
  rintro ⟨w, hw, e⟩
  have e := e 0 1 rfl
  simp only [List.forall_mem_cons, e] at hw
  revert hw
  generalize w 1 = j
  fin_cases j <;> simp

end Cascade.Histories.Records
