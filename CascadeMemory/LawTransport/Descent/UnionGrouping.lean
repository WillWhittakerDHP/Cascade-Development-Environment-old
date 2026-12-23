import CascadeMemory.LawTransport.Descent.PipesOutlets

/-!
# The image of functionality under union grouping is local

The unions of outlets that functional configurations give to the groups are cut out by a condition on each group
separately (`local_groupUnion_image`), although functionality does not descend along this grouping when a group has two
pipes and there are two outlets (`not_descends_groupUnion`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport.Pipes

open Set

theorem local_groupUnion_image {P G O : Type*} (α : P → G) :
    Local (fun g (S : G → Set O) => S g) (groupUnion α '' Fun) := by
  refine ⟨fun g => {s | ∃ r : {p // α p = g} → O, s = range r}, ?_⟩
  ext S
  simp only [mem_iInter, mem_preimage]
  constructor
  · rintro ⟨R, hR, rfl⟩ g
    choose r hr hu using hR
    refine ⟨fun p => r p, ?_⟩
    ext o
    exact ⟨fun ⟨p, hp, ho⟩ => ⟨⟨p, hp⟩, (hu p o ho).symm⟩, fun ⟨p, e⟩ => ⟨p, p.2, e ▸ hr p⟩⟩
  · intro h
    choose r hr using h
    refine ⟨fun p => {r (α p) ⟨p, rfl⟩}, fun p => ⟨_, rfl, fun _ h => h⟩, funext fun g => ?_⟩
    rw [hr g]
    ext o
    exact ⟨by rintro ⟨p, rfl, rfl⟩; exact ⟨_, rfl⟩, by rintro ⟨⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl, rfl⟩⟩

end Cascade.LawTransport.Pipes
