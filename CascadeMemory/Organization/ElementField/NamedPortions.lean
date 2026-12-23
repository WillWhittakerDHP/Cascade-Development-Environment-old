import CascadeMemory.Organization.ElementField.FieldFormula

/-!
# The landing field under a choice of named portions and of laws

In the integrated example, with the perspective premise at portion `0` and the licence `x ≠ 3` kept,
`field_admissible` gives the landing field for any set of named portions, with the interior premise and the
typed relation each kept or withdrawn.  Withdrawing either admits every portion except `0` and `3`: the
typed relation constrains every portion, but `0` stays excluded by the perspective premise.  With both kept
the landing is a named portion, so which portions are named is itself a premise: naming one more than
`0`, `1` and `3` leaves the landing undetermined.
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.Integrated
open Cascade.Answer Organization.Integrated

/-- The admissible (supply bit, class) pairs when `N` is the set of named portions, with the interior
premise if `interior` and the typed relation if `cross`. -/
def admissible (N : Set ℕ) (interior cross : Prop) (x : ℕ) : Set (Bool × AClass) :=
  {a | (cross → Cross a.2 a.1) ∧ (interior → x ∉ N → a.2 = .liner) ∧ (x = 0 → a.1 = false)}

theorem admissible_named : admissible {x | Named x} True True = A True := by
  funext x; ext a; simp [admissible, A]

theorem field_admissible (N : Set ℕ) (interior cross : Prop) :
    Field (elementFamily (admissible N interior cross) LicX R) Prod.fst =
      {x | x ≠ 0 ∧ x ≠ 3 ∧ (interior → cross → x ∈ N)} := by
  rw [field_elementFamily _ _ _ fun x => ⟨(false, .liner), by simp [admissible, Cross]⟩]
  ext x
  simp only [reachSet, admissible, R, LicX, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h3, ⟨b, c⟩, ⟨hx, hi, h0⟩, rfl⟩
    refine ⟨fun h => by simpa using h0 h, h3, fun i k => by_contra fun hn => ?_⟩
    simpa [show c = .liner from hi i hn, Cross] using hx k
  · rintro ⟨h0, h3, h⟩
    by_cases hc : cross
    · exact ⟨h3, (true, .body), ⟨fun _ => trivial, fun i hn => absurd (h i hc) hn, fun e => absurd e h0⟩, rfl⟩
    · exact ⟨h3, (true, .liner), ⟨fun k => absurd k hc, fun _ _ => rfl, fun e => absurd e h0⟩, rfl⟩

end Cascade.Organization.ElementField.Integrated
