import CascadeMemory.Language.Identifications.DistributiveEncoding

/-!
# Faithful encodings of identifications

`no_distributive_encoding` excludes injective maps into a distributive lattice that carry merge and common
refinement together.  On a well-ordered carrier, labelling every handle by the least member of its class is
injective (`leastLabel_injective`), and on any carrier some injective map into a power set carries merge
alone to union (`exists_merge_encoding`).
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications.FaithfulEncodings

variable {α : Type*}

/-- The canonical label of a handle: the least member of its class. -/
noncomputable def leastLabel [LinearOrder α] [WellFoundedLT α] (r : Setoid α) (x : α) : α :=
  wellFounded_lt.min {y | r x y} ⟨x, r.refl' x⟩

theorem leastLabel_eq_iff [LinearOrder α] [WellFoundedLT α] (r : Setoid α) {x y : α} :
    leastLabel r x = leastLabel r y ↔ r x y := by
  have mem : ∀ z, r z (leastLabel r z) := fun z => wellFounded_lt.min_mem {y | r z y} _
  refine ⟨fun h => r.trans' (mem x) (h ▸ r.symm' (mem y)), fun h => ?_⟩
  have : {z | r x z} = {z | r y z} := Set.ext fun z => ⟨r.trans' (r.symm' h), r.trans' h⟩
  simp only [leastLabel, this]

theorem leastLabel_injective [LinearOrder α] [WellFoundedLT α] :
    Function.Injective (leastLabel (α := α)) := fun r s h =>
  Setoid.ext fun x y => by rw [← leastLabel_eq_iff r, h, leastLabel_eq_iff s]

theorem exists_merge_encoding : ∃ φ : Setoid α → Set (Setoid α),
    Function.Injective φ ∧ ∀ r s, φ (r ⊔ s) = φ r ∪ φ s :=
  ⟨fun r => (Set.Ici r)ᶜ, compl_injective.comp Set.Ici_injective, fun r s => by
    simp only [← Set.Ici_inter_Ici, Set.compl_inter]⟩

end Cascade.Language.Identifications.FaithfulEncodings
