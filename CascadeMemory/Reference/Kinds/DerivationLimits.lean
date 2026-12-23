import CascadeMemory.Reference.Kinds.DegreesOfFreedom

/-!
# What members and joint images leave open

One attribution can be derivable from another on every member of a class of families, with no derivation for the
whole class (`members_resolve_schematicallyFree`).  Every law between two attributions is the joint image of a
family in which a third attribution mediates it (`exists_mediated`), so a joint image does not show that its two
participants are directly related.
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.DegreesOfFreedom

open Cascade.Family Cascade.Observation
open JointIdentification.Trials (jointImage)

theorem members_resolve_schematicallyFree : ∃ 𝒞 : Set (Set (Bool × Bool)),
    (∀ Γ ∈ 𝒞, Resolves Γ Prod.snd Prod.fst) ∧ SchematicallyFree 𝒞 Prod.fst Prod.snd := by
  refine ⟨{{(false, false)}, {(true, false)}}, ?_, (schematicallyFree_iff_freeOf_sUnion _ _ _).2
    ⟨(false, false), by simp, (true, false), by simp, rfl, by decide⟩⟩
  rintro _ (rfl | rfl) _ rfl _ rfl _ <;> rfl

/-- The mediator `c` screens off the two participants: with `c` fixed, their values combine freely. -/
theorem exists_mediated {K L : Type} (law : K → L → Prop) : ∃ (C : Type) (Γ : Set (K × C × L)),
    jointImage Γ Prod.fst (fun m => m.2.2) = {p | law p.1 p.2} ∧
      ∀ c, FreelyCombinable (restrict Γ fun m => m.2.1 = c) Prod.fst fun m => m.2.2 := by
  refine ⟨K, {m | m.2.1 = m.1 ∧ law m.1 m.2.2}, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨m, hm, e⟩
      cases e; exact hm.2
    · exact fun h => ⟨(a, a, b), ⟨rfl, h⟩, rfl⟩
  · rintro c ⟨a, b⟩ ⟨⟨m, ⟨⟨h, -⟩, hc⟩, rfl⟩, ⟨m', ⟨⟨h', hl⟩, hc'⟩, rfl⟩⟩
    exact ⟨m', ⟨⟨h', hl⟩, hc'⟩, Prod.ext (h'.symm.trans (hc'.trans (hc.symm.trans h))) rfl⟩

end Cascade.Reference.Kinds.DegreesOfFreedom
