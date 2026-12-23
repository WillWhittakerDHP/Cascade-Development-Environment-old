import CascadeMemory.Organization.Lift.Passage

/-!
# Passage through a middle whole as an iterated composition

Getting through is passage and then departure, composed through `Y` twice (`through_iff_ex_compVia_compVia`), so
`through_iff` also follows from `Organization.Lift.ex_compVia_iff` with the right relation `compVia P S Y`.

Composition that respects states implies composition of the members through the projected middle whole
(`member_of_state`). The converse fails (`Examples.StateLevel.state_level_fails`).
-/

namespace Cascade.Organization.Lift.Passage

open _root_.Organization.Lift _root_.Organization.Incidence Passage

variable {A M C St : Type}

theorem through_iff_ex_compVia_compVia (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ Ex (compVia R (compVia P S Y) Y) X Z := by
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩
    exact ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
  · rintro ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩


theorem member_of_state (R : A → M × St → Prop) (P : M → M → Prop) (K : St → St → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set (M × St)) (Z : Set C) :
    Through R (prodRel P K) S X Y Z →
      Through (memberL R) P (memberR S) X (Prod.fst '' Y) Z := by
  rintro ⟨x, hx, ⟨y, s⟩, hy, ⟨y', s'⟩, hy', z, hz, hr, ⟨hp, -⟩, hs⟩
  exact ⟨x, hx, y, ⟨_, hy, rfl⟩, y', ⟨_, hy', rfl⟩, z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩

end Cascade.Organization.Lift.Passage
