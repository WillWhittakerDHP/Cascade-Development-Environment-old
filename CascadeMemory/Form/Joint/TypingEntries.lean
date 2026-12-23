import CascadeMemory.Support.Relevance.FiniteDifferences
import Form.JointPotential

/-!
# When a typing entry is needed

A semantic standard for the needs that come from no slot.  A typing entry gives a bearer the content of a type together
with its role bindings, so these needs are entries, or bindings within entries.  An entry is needed when two finite
supplies of entries that differ only there give the question a different supplied verdict, fidelity or invariance; having
no entry counts as a value.  The needed entries are the least set on which supplies must agree for these three to agree
(`isLeast_entryNeeded`), and constraint lists that are equivalent under every supply need the same entries
(`entryNeeded_repackage`).  As for slot instances, the other entries range over all supplies, well formed or not.
`Form.Joint.JInput.nonSlotNeeds` judges the constraints as written instead; the two are not compared here, and no
procedure for needed entries is given.
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form.Joint _root_.Form.Joint.JInput Cascade.Support.Relevance

/-- For each bearer and type the role bindings of its typing entry, if it has one. -/
abbrev Entries := ℕ × String → Option (List (ℕ × ℕ))

/-- The supplies with finitely many entries. -/
def finiteEntries : Set Entries := {x | {k | x k ≠ none}.Finite}

variable (J : JInput) (q : JQ)

open Classical in
/-- The input with its typing entries replaced by those of `x`, or by none if `x` has infinitely many. -/
noncomputable def withEntries (x : Entries) : JInput :=
  { J with typing := if h : {k | x k ≠ none}.Finite then
      h.toFinset.toList.filterMap fun k => (x k).map fun β => (k.1, k.2, β) else [] }

/-- What decides the answer: the supplied verdict, whether the supplied meaning is relative, and invariance. -/
noncomputable def standing (x : Entries) : Verdict × Prop × Prop :=
  ((withEntries J x).jVerdict q, (withEntries J x).SuppliedRelative q, (withEntries J x).CRInvariant q)

/-- Two finite supplies that differ only at the entry `k` give the question a different standing. -/
def EntryNeeded (k : ℕ × String) : Prop := Flip finiteEntries (standing J q) k

theorem isLeast_entryNeeded :
    IsLeast {E | Determines finiteEntries (standing J q) E} {k | EntryNeeded J q k} := by
  refine isLeast_flip (fun x hx y hy k => (hx.union hy).subset fun j hj => ?_)
    (fun x hx y hy => (hx.union hy).subset fun j hj => ?_) _
  · by_cases h : j = k
    · subst h; exact .inr (by simpa using hj)
    · exact .inl (by simpa [h] using hj)
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hj (h.1.trans h.2.symm)

theorem entryNeeded_repackage {cs : List JF} (h : ∀ x, (withEntries J x).ConsEquiv cs) (k : ℕ × String) :
    EntryNeeded { J with constraints := cs } q k ↔ EntryNeeded J q k := by
  have : standing { J with constraints := cs } q = standing J q := funext fun x =>
    Prod.ext (jVerdict_repackage _ (h x) q) (Prod.ext (propext (suppliedRelative_repackage _ (h x) q))
      (propext (crInvariant_repackage _ (h x) q)))
  rw [EntryNeeded, this, EntryNeeded]

end Cascade.Form.Joint
