import CascadeMemory.Organization.CellScope.MarkerValues
import CascadeMemory.Organization.CellScope.SignedCoverage
import CascadeMemory.Organization.CellScope.SplitCondition

/-!
# What encodings of partly open records miss

Moving the open classes of one bearer into a new perspective can leave an open entry of another bearer under a `listed` no
(`moved_classes_miss_open`).  The signed encodings of records with entries yes, no and open are exactly the classifications
that put no bearer in both sign classes of a class (`exists_signed_iff`), so they hold no conflict.  Nor do they
hold a dependency among open entries, such as "at most one of these two": the completions of a record are a product over its
open entries, and families with the same separate statuses can differ (`PartialClassification.Marginals.mixClosed_iff_pi`,
`PartialClassification.Marginals.Examples.TwoBitWitness.sameMarg`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope
open Cascade Cascade.Answer _root_.Organization.CellGen Examples.MoveOpenClasses SplitCondition

/-- `SM` moves the open classes `1` and `2` of bearer `20` into their own perspective; bearer `21` is in class `1` and open
at class `2`.  `SR` has one perspective per class.  Asked whether `21` is in class `2`, both answer *no*, and only `SR` marks
the open entry. -/
theorem moved_classes_miss_open :
    (rec 1 20 = none ∧ rec 2 20 = none ∧ rec 1 21 = some true ∧ rec 2 21 = none) ∧
      (semanticAnswer (Iw SplitCondition.SM 21) (inBlob 5) = no ∧
        SplitCondition.SM.cellScope (Iw SplitCondition.SM 21) (inBlob 5) = .listed) ∧
      semanticAnswer (Iw SR 21) (inBlob 6) = no ∧
        SR.cellScope (Iw SR 21) (inBlob 6) = .unclassifiedAlong [(2, [21])] := by
  refine ⟨by decide, ⟨?_, by decide⟩, ?_, by decide⟩
  · exact (Listing.semanticAnswer_single _).trans (congrArg _ (if_neg fun h =>
      absurd ((Listing.constituent_class_iff SplitCondition.SM (k := 2) (by decide) 21).1 h).2 (by decide)))
  · exact (Listing.semanticAnswer_single _).trans (congrArg _ (if_neg fun h =>
      absurd ((Listing.constituent_class_iff SR (k := 2) (by decide) 21).1 h).2 (by decide)))

theorem SignedCoverage.exists_signed_iff (c : ℕ → ℕ → Bool) (n np : ℕ) (tag : ℕ → ℕ) (bs : List ℕ) :
    (∃ r, (signed n np tag bs r).cls = c) ↔ ∀ j b, ¬ (c (2 * j) b = true ∧ c (2 * j + 1) b = true) := by
  constructor
  · rintro ⟨r, rfl⟩ j b
    cases h : r j b <;> simp [signed, show (2 * j + 1) / 2 = j by omega, h]
  · intro h
    refine ⟨fun j b => if c (2 * j) b then some true else if c (2 * j + 1) b then some false else none, ?_⟩
    funext k b
    have := h (k / 2) b
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have e' : 2 * (k / 2) = k := by omega
      rw [e'] at this
      cases h₁ : c k b <;> cases h₂ : c (k + 1) b <;> simp_all [signed]
    · have e' : 2 * (k / 2) + 1 = k := by omega
      rw [e'] at this
      cases h₁ : c k b <;> cases h₂ : c (2 * (k / 2)) b <;> simp_all [signed]

end Cascade.Organization.CellScope
