import Cascade.Reference.Consequences

/-!
# Distinctness when a description may refer to nothing

Co-reference is symmetric and transitive, and a description co-refers with itself exactly when it refers
(`corefA_refl_iff`).  That two descriptions refer to two bearers is therefore more than the failure of co-reference: it
is that failure together with co-reference of each with itself (`two_referents_iff`).  For two descriptions that both
refer it is just the failure; if one refers to nothing they neither co-refer nor refer to two bearers.  A single
Boolean for co-reference of the two does not settle it (`coref_not_enough`), since its complement also holds when one of
them refers to nothing.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.PartialDesignation

theorem two_referents_iff (W : World) (d e : Nat) :
    (∃ b c, W.ref d = some b ∧ W.ref e = some c ∧ b ≠ c) ↔ corefA W d d ∧ corefA W e e ∧ ¬ corefA W d e := by
  simp only [corefA]
  grind

theorem coref_not_enough {d e : Nat} (hde : d ≠ e) :
    ¬ ∃ g : Prop → Prop, ∀ W : World, (∃ b c, W.ref d = some b ∧ W.ref e = some c ∧ b ≠ c) ↔ g (corefA W d e) := by
  rintro ⟨g, hg⟩
  have h1 := hg ⟨some, fun _ => true, fun _ _ => false⟩
  have h2 := hg ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
  simp [corefA, hde, hde.symm] at h1 h2
  exact h2 h1

end Cascade.Reference.Identity.PartialDesignation
