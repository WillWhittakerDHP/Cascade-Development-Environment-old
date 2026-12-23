import CascadeMemory.Withdrawal.Cuts.Composition
import CascadeMemory.Family.UpperSets.IdentificationCost

/-!
# Supports across a cut

When matched pairs glue, a set of requirements excludes a reading across a cut exactly when it blocks one side at every
separator value (`supports_iff_general`). A reading with one minimal admitting withdrawal for each of `n` separator
values can therefore have `2 ^ n` minimal supports (`ncard_minimal_supports`). A set of requirements can be consistent
on each side and jointly inconsistent, so inconsistent sets have to be removed after composing
(`consistent_sides_inconsistent_whole`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Set

/-- At each separator value `j` one left witness violates `(j, false)` and one right witness violates `(j, true)`. -/
theorem ncard_minimal_supports {J : Type} [Fintype J] :
    let k : J → Unit := fun _ => ()
    let adm := AdmW k (fun j => {(j, false)}) k (fun j => {(j, true)}) (W := Matched (id : J → J) id)
      (fun p => p.1.1) (fun p => p.1.2) () ()
    (minSet {D | adm D}).ncard = Fintype.card J ∧ (minSet {S | ¬ adm Sᶜ}).ncard = 2 ^ Fintype.card J := by
  intro k adm
  have h : {D | adm D} = {S : Set (J × Bool) | ∃ j, ∀ b, (j, b) ∈ S} := by
    ext D
    change adm D ↔ _
    simp only [adm, compose_adm_shared]
    simp [Composed, AdmS, k]
  have hU : IsUpperSet {D | adm D} := fun _ _ h ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, h3.trans h⟩
  have := Family.UpperSets.ncard_containing_pair (J := J)
  simp only [← h, Family.UpperSets.Boundary.blocker_eq hU] at this
  exact ⟨this.1, this.2.1⟩

/-- The separator value is the left reading; the left half `true` violates the requirement `true` and the right half
`false` the requirement `false`. Both requirements together can be met on each side and by no whole, although `{true}`
alone excludes the reading `true` and is met by a whole. So the consistent sets that exclude a reading are not closed
under adding requirements. -/
theorem consistent_sides_inconsistent_whole :
    let vL : Bool → Set Bool := fun t => {c | c = true ∧ t = true}
    let vR : Bool → Set Bool := fun t => {c | c = false ∧ t = false}
    let k : Bool → Unit := fun _ => ()
    let adm := Composed id id vL id k vR
    ((∃ t u, AdmS id id vL t u univᶜ) ∧ ∃ t v, AdmS id k vR t v univᶜ) ∧ (∀ u v, ¬ adm u v univᶜ) ∧
      ¬ adm true () {true}ᶜ ∧ adm false () {true}ᶜ := by
  simp [Composed, AdmS, Set.subset_def]

end Cascade.Withdrawal.Cuts.Composition
