import CascadeMemory.Family.Restriction.CoordinateRestriction

/-!
# Fixing the guidance of one known physical account

When the physical account is known, fixing any guidance still open leaves it unchanged and settles every question
about the pair, at the answer that guidance gives.  So one limit can settle compliance as met and another as missed.
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

theorem fixed_guidance_settles {P G A : Type} {Γ : Set (P × G)} {p : P} (hp : ∀ s ∈ Γ, s.1 = p) {g : G}
    (hg : (p, g) ∈ Γ) (q : P × G → A) :
    Prod.fst '' guidanceAct Γ (· = g) = Prod.fst '' Γ ∧ Field.Determined (guidanceAct Γ (· = g)) q (q (p, g)) := by
  refine ⟨(Set.image_mono (guidanceAct_subset Γ _)).antisymm ?_, ⟨_, hg, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨hg, rfl⟩, (hp s hs).symm⟩
  · rintro ⟨a, b⟩ ⟨hs, rfl⟩
    rw [show a = p from hp _ hs]

end Cascade.Family.Restriction
