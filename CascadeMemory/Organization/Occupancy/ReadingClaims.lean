import CascadeMemory.Organization.Occupancy.Misaddressing

/-!
# Interpretation is not a matter of address

A claim is an address with the set of values it allows there.  Two claims say the same, under every assignment of
values, iff they allow the same values and, unless they allow none or all, their addresses name one bearer and one
quantity (`sameClaim_iff`).  So a report read at its right address under a wrong reading relation, which allows other
values, is not a report misaddressed: no change of address puts it right.  Taking an indication for the physical
quantity, or a test for one made under other conditions, is a change of address only if the two are listed as
quantities with values of their own.  A set-point display read as the compartment's temperature admits both repairs:
the claim can be moved to the register, or kept at the compartment with other values allowed.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Misaddressing

variable {R K Q V : Type}

theorem sameClaim_iff (occ : R → K) (a b : (R ⊕ K) × Q) (P P' : Set V) :
    (∀ c, reading occ c a ∈ P ↔ reading occ c b ∈ P') ↔
      P = P' ∧ (P = ∅ ∨ P = Set.univ ∨ Sum.elim occ id a.1 = Sum.elim occ id b.1 ∧ a.2 = b.2) := by
  classical
  constructor
  · intro h
    obtain rfl : P = P' := Set.ext fun v => h fun _ _ => v
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => or_iff_not_imp_left.2 fun h1 => ?_⟩
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 h0
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem P).1 h1
    by_contra hab
    have := h fun k q => if Sum.elim occ id a.1 = k ∧ a.2 = q then v else w
    simp [reading, hab, hv, hw] at this
  · rintro ⟨rfl, rfl | rfl | ⟨h1, h2⟩⟩ c
    · simp
    · simp
    · simp [reading, h1, h2]

end Cascade.Organization.Occupancy.Misaddressing
