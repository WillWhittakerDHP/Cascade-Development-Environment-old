import CascadeMemory.Histories.Time.EditAndSupply

/-!
# When an edit and a change of supply can always change places

For the edits and changes of supply of `EditAndSupply.lean`, every edit followed by a change of supply can be made in
the other order exactly when, for each constitution and each step of the source, three of the four combinations of old
and edited constitution with old and new level being possible, and the guard holding at the old level, give the fourth
and the guard at the new level (`edit_supply_le_iff_levels`); `supply_edit_le_iff_levels` is the converse exchange.

* The two orders lead between the same pairs if, for every constitution with a formed value at some level at which the
  guard holds, the guard holds at every level and the edit keeps the possible levels (`edit_supply_eq`).
* The guard alone can fix the order, although every constitution is possible at every level (`guard_fixes_order`): there
  the source goes from the level `false` to `true`, and the edit is allowed at the level `false` only.
* If constitution and level determine a formed value of the receiver, a change of supply that leaves the level as it was
  leaves the receiver as it was (`receiver_eq_of_level_eq`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.EditAndSupply

open Relation

variable {U V B R : Type*} {Ψ : U → Prop} {Φ : V → Prop} {β : V → B} {ρ : V → R} {sup : U → R} {G : B → R → Prop}
  {upd : B → B} {Op : U → U → Prop}

theorem edit_supply_le_iff_levels :
    Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) ≤ Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) ↔
      ∀ u u' b, Op u u' → Ψ u → Ψ u' → Completes Φ β ρ b (sup u) → Completes Φ β ρ (upd b) (sup u) →
        Completes Φ β ρ (upd b) (sup u') → G b (sup u) → G b (sup u') ∧ Completes Φ β ρ b (sup u') := by
  rw [edit_supply_le_iff]
  constructor
  · rintro H u u' _ ho hu hu' ⟨v, hv, rfl, hr⟩ h ⟨w, hw, hb, hr'⟩ hG
    exact H (u, v) (u', w) (edit_supply_iff.2 ⟨⟨⟨hu, hv, hr⟩, ⟨hu', hw, hr'⟩, ho, hb⟩, hG, h⟩)
  · intro H x y h
    obtain ⟨⟨hx, hy, ho, hb⟩, hG, hc⟩ := edit_supply_iff.1 h
    exact H _ _ _ ho hx.1 hy.1 ⟨_, hx.2.1, rfl, hx.2.2⟩ hc ⟨_, hy.2.1, hb, hy.2.2⟩ hG

theorem supply_edit_le_iff_levels :
    Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) ≤ Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) ↔
      ∀ u u' b, Op u u' → Ψ u → Ψ u' → Completes Φ β ρ b (sup u) → Completes Φ β ρ b (sup u') →
        Completes Φ β ρ (upd b) (sup u') → G b (sup u') → G b (sup u) ∧ Completes Φ β ρ (upd b) (sup u) := by
  rw [supply_edit_le_iff]
  constructor
  · rintro H u u' _ ho hu hu' ⟨v, hv, rfl, hr⟩ h ⟨w, hw, hb, hr'⟩ hG
    exact H (u, v) (u', w) (supply_edit_iff.2 ⟨⟨⟨hu, hv, hr⟩, ⟨hu', hw, hr'⟩, ho, hb⟩, hG, h⟩)
  · intro H x y h
    obtain ⟨⟨hx, hy, ho, hb⟩, hG, hc⟩ := supply_edit_iff.1 h
    exact H _ _ _ ho hx.1 hy.1 ⟨_, hx.2.1, rfl, hx.2.2⟩ hc ⟨_, hy.2.1, hb, hy.2.2⟩ hG

theorem edit_supply_eq (hG : ∀ b r r', Completes Φ β ρ b r → G b r → G b r')
    (hS : ∀ b r r', Completes Φ β ρ b r → G b r → (Completes Φ β ρ b r' ↔ Completes Φ β ρ (upd b) r')) :
    Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) = Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) :=
  le_antisymm
    (edit_supply_le_iff_levels.2 fun _ _ _ _ _ _ k _ h h' => ⟨hG _ _ _ k h', (hS _ _ _ k h').2 h⟩)
    (supply_edit_le_iff_levels.2 fun _ _ _ _ _ _ h k _ h' => ⟨hG _ _ _ k h', (hS _ _ _ k h').1 h⟩)

theorem receiver_eq_of_level_eq {x y : U × V} (hinj : {v | Φ v}.InjOn fun v => (β v, ρ v))
    (h : supply Ψ Φ β ρ sup Op x y) (e : sup y.1 = sup x.1) : y.2 = x.2 :=
  hinj h.2.2.2.2.1 h.2.2.1.2.1 (Prod.ext h.2.1 (h.2.2.2.2.2.trans (e.trans h.2.2.1.2.2.symm)))

theorem guard_fixes_order :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun _ => True) Prod.fst Prod.snd id
      (fun _ r => r = false) fun _ => true
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun _ => True) Prod.fst Prod.snd id
      fun u u' => u = false ∧ u' = true
    (∀ b r, Completes (Z := Bool × Bool) (fun _ => True) Prod.fst Prod.snd b r) ∧
      Comp e s (false, false, false) (true, true, true) ∧ ¬ Comp s e (false, false, false) (true, true, true) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

end Cascade.Histories.Time.EditAndSupply
