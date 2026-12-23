import CascadeMemory.Answer.Coarse.CoarseRecordFields
import CascadeMemory.Assembly.Ports.PassivePartners
import CascadeMemory.Withdrawal.Partners.Equivalence

/-!
# Port laws told apart by a class of partners

The partners in `P` meet a law in parallel, and one asks at each drop which of the totals in `T` the pair admits.  Two
laws get the same answers from every partner exactly when their profiles on the partners' test sets agree
(`parallel_agree_iff_profileEq`).  The partner reads the shared drop, so that drop is part of what the interface
carries.  For zero total take `T = {0}`: at the drop `v` the test sets are the flow sets of the partners there,
negated.  When the laws and the partners are passive and `(0, 0)` lies in each, zero total reads only the hold set of a
law (`passive_partners_agree_iff`); a passive partner without `(0, 0)` can read more (`passive_partner_separates`).
Series composites are the same statement with drop and flow exchanged, since `series L S v i` is
`parallel (flip L) (flip S) i v`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse Withdrawal.Partners

theorem parallel_agree_iff_profileEq {K : Type} [CommRing K] (P : Set (K → K → Prop)) (T : Set K)
    (L L' : K → K → Prop) :
    let atDrop : (K → K → Prop) → K → K × K → Prop := fun L v p => p.1 = v ∧ L v p.2
    let reader : (K → K → Prop) → K × K → T → Prop := fun S p t => S p.1 (t - p.2)
    (∀ S ∈ P, ∀ v, ∀ t ∈ T, parallel L S v t ↔ parallel L' S v t) ↔
      ProfileEq (Tests (reader '' P)) (atDrop L) (atDrop L') := by
  intro atDrop reader
  have e (L S : K → K → Prop) (v : K) (t : T) :
      Relation.Comp (atDrop L) (reader S) v t ↔ parallel L S v t := by
    constructor
    · rintro ⟨⟨_, i⟩, ⟨rfl, h⟩, h'⟩
      exact ⟨i, _, by simp, h, h'⟩
    · rintro ⟨i, j, e, h, h'⟩
      exact ⟨(v, i), ⟨rfl, h⟩, by simpa [reader, e] using h'⟩
  rw [← pequiv_iff_profileEq]
  simp only [Withdrawal.Partners.PEquiv, Set.forall_mem_image, funext_iff, eq_iff_iff, e, Subtype.forall]

end Cascade.Assembly.Ports
