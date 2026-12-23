import CascadeMemory.Answer.Field.Realization2
import CascadeMemory.Answer.Field.WithdrawalNotRestriction

/-!
# Creative supply can have an antitone field

A supplier that *makes* a meaning available (availability strictly grows with the standing
suppliers) can still produce an antitone answer field, which is then a restriction field by
`Cascade.Answer.Field.Realization.field_anti_converse`.  That creating a meaning is not a restriction holds for the
expansion family (`expansion_not_fam`, by `Cascade.Support.fam_anti`), not for the field.

A case with no available meaning reads `uninterpreted`; an interpreted pair reads out its value (here always `no`).
-/

namespace Cascade.Answer.Field.CreativeSupply
open Cascade Realization Realization.Withdrawal

/-- Meanings available at case `x` with standing suppliers `S`: case `true` always has a meaning;
case `false` has one only when the supplier `()` stands. -/
def avail (S : Set Unit) (x : Bool) : Set Unit :=
  if x then Set.univ else {_m | () ∈ S}

theorem avail_mono {S T : Set Unit} (h : S ⊆ T) (x : Bool) : avail S x ⊆ avail T x := by
  cases x
  · intro m hm; exact h hm
  · intro m hm; exact hm

/-- The supplier creates a meaning: none at `false` without it, one with it. -/
theorem avail_creates : avail ∅ false = ∅ ∧ () ∈ avail {()} «false» := by
  refine ⟨?_, ?_⟩
  · ext m; simp [avail]
  · simp [avail]

/-- The field of this supply is `lastSupplierField`.  The left-hand side collects the readouts of interpreted pairs, and
`uninterpreted` for each case with no available meaning. -/
theorem creativeField_eq (S : Set Unit) :
    {o | (∃ x m, m ∈ avail S x ∧ o = Outcome.no) ∨
        (∃ x, avail S x = ∅ ∧ o = Outcome.uninterpreted)} = lastSupplierField S := by
  ext o
  constructor
  · rintro (⟨x, m, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hS => ?_, rfl⟩
      cases x
      · have h : () ∈ avail S «false» := hS
        rw [hx] at h; exact h
      · have h : () ∈ avail S «true» := Set.mem_univ _
        rw [hx] at h; exact h
  · rintro (rfl | ⟨hS, rfl⟩)
    · exact Or.inl ⟨true, (), Set.mem_univ _, rfl⟩
    · refine Or.inr ⟨false, ?_, rfl⟩
      ext m; exact ⟨fun h => hS h, fun h => h.elim⟩

/-- The creative-supply field is antitone, hence a restriction field over *some* carrier. -/
theorem creativeField_realized :
    ∃ (M : Type) (base : Set M) (prem : Unit → M → Prop) (q : M → Withdrawal.Outcome),
      ∀ S, Answer.Field (Support.fam base prem S) q =
        {o | (∃ x m, m ∈ avail S x ∧ o = Outcome.no) ∨
        (∃ x, avail S x = ∅ ∧ o = Outcome.uninterpreted)} := by
  obtain ⟨M, base, prem, q, h⟩ := field_anti_converse lastSupplierField lastSupplierField_anti
  exact ⟨M, base, prem, q, fun S => (h S).trans (creativeField_eq S).symm⟩

/-- The expansion family itself grows with supply. -/
def expansion (S : Set Unit) : Set (Bool × Unit) := {p | p.2 ∈ avail S p.1}

/-- So it is not `Support.fam` of any fixed base and premises, although its field is that of some restriction
(`creativeField_realized`). -/
theorem expansion_not_fam :
    ¬ ∃ (base : Set (Bool × Unit)) (prem : Unit → Bool × Unit → Prop),
      ∀ S, Support.fam base prem S = expansion S := by
  rintro ⟨base, prem, h⟩
  have hsub : Support.fam base prem {()} ⊆ Support.fam base prem ∅ :=
    Support.fam_anti (Set.empty_subset _)
  rw [h, h] at hsub
  have hin : ((false, ()) : Bool × Unit) ∈ expansion {()} := by
    show () ∈ avail {()} false
    exact avail_creates.2
  have := hsub hin
  have h2 : () ∈ avail ∅ «false» := this
  rw [avail_creates.1] at h2
  exact h2

end Cascade.Answer.Field.CreativeSupply
