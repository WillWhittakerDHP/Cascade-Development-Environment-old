import CascadeMemory.State.Present.FreeBeyondOrganization

/-!
# One organization, two observations

A question is free beyond the organization exactly when, on the presents of some one organization, two values can be
observed whose admitted families are nonempty and disjoint (`freeBeyond_iff_two_observations`).  The link that is open
or closed is an instance (`valve_freeBeyond`), with "connected" and "not connected" as the observations.
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Cascade.Family
open Cascade.Reference.Kinds.DegreesOfFreedom (FreeOf)

theorem freeBeyond_iff_two_observations {M Org A : Type} {Γ : Set M} {org : M → Org} {q : M → A} :
    FreeOf Γ q org ↔ ∃ o a a',
      let admits := fun v => restrict (restrict Γ fun m => org m = o) fun m => q m = v
      (admits a).Nonempty ∧ (admits a').Nonempty ∧ Disjoint (admits a) (admits a') := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩
    exact ⟨org m, q m, q m', ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', ⟨hm', e.symm⟩, rfl⟩,
      Set.disjoint_left.2 fun _ h h' => hne (h.2.symm.trans h'.2)⟩
  · rintro ⟨o, a, a', ⟨m, hm, h⟩, ⟨m', hm', h'⟩, hd⟩
    exact ⟨m, hm.1, m', hm'.1, hm.2.trans hm'.2.symm, fun e =>
      Set.disjoint_left.1 hd ⟨hm, h⟩ ⟨hm, e.trans h'⟩⟩

end Cascade.State.Present
