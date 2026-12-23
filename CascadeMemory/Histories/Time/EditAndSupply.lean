import CascadeMemory.Histories.Time.Followers
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# An edit of one part and a change of what it is supplied with, in either order

A pair consists of a source and a receiver.  The value of the receiver has a constitution `β` and a level `ρ`, and in a
formed pair (`Joint`) the level is the one that the source supplies.  An edit changes the constitution by `upd`, under a
guard that reads the constitution and the level, and leaves the source as it is (`edit`).  A change of supply is a step
of the source, at which the receiver takes the new level with its constitution kept (`supply`).  Both are joint steps
of the two parts (`pairStep`), and the receiver may reach every formed value with the constitution and the level
required.  If `Op` leads from formed values to formed values, a change of supply is `followStep` with the receiver as
the follower (`supply_eq_followStep`).

Between two pairs, the edit can come first exactly when the guard holds and the edited constitution has a formed value,
both at the old level (`edit_supply_iff`), and the change of supply can come first exactly when the original
constitution has a formed value and the guard holds, both at the new level (`supply_edit_iff`).  So the edit can always
be moved after the change of supply if and only if those two conditions hold at the new level wherever the edit can come
first (`edit_supply_le_iff`), and similarly for the other direction (`supply_edit_le_iff`).  Neither holds in general:
an edit may be what makes the new level possible (`edit_enables_supply`), and a change of supply may be what makes the
edited constitution possible (`supply_enables_edit`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.EditAndSupply

open Relation

variable {U V B R : Type*}

section
variable (Ψ : U → Prop) (Φ : V → Prop) (β : V → B) (ρ : V → R) (sup : U → R)

/-- Both parts are formed, and the receiver has the supplied level. -/
def Joint (x : U × V) : Prop := Ψ x.1 ∧ Φ x.2 ∧ ρ x.2 = sup x.1

/-- The receiver alone is edited, under the guard `G`. -/
abbrev edit (G : B → R → Prop) (upd : B → B) : U × V → U × V → Prop :=
  pairStep (Joint Ψ Φ ρ sup) (fun u u' => u' = u) fun v v' => G (β v) (ρ v) ∧ β v' = upd (β v)

/-- The source takes the step `Op`, and the receiver keeps its constitution. -/
abbrev supply (Op : U → U → Prop) : U × V → U × V → Prop := pairStep (Joint Ψ Φ ρ sup) Op fun v v' => β v' = β v

end

variable {Ψ : U → Prop} {Φ : V → Prop} {β : V → B} {ρ : V → R} {sup : U → R} {G : B → R → Prop} {upd : B → B}
  {Op : U → U → Prop} {x y : U × V}

theorem supply_eq_followStep (h : ∀ u u', Op u u' → Ψ u ∧ Ψ u') : supply Ψ Φ β ρ sup Op = followStep Op sup Φ β ρ :=
  (followStep_eq_pairStep h sup Φ β ρ).symm

theorem edit_supply_iff : Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) x y ↔
    (Joint Ψ Φ ρ sup x ∧ Joint Ψ Φ ρ sup y ∧ Op x.1 y.1 ∧ β y.2 = upd (β x.2)) ∧
      G (β x.2) (sup x.1) ∧ Completes Φ β ρ (upd (β x.2)) (sup x.1) := by
  constructor
  · rintro ⟨⟨_, v⟩, ⟨rfl, ⟨hG, hb⟩, hx, hm⟩, ho, hb', -, hy⟩
    exact ⟨⟨hx, hy, ho, hb'.trans hb⟩, hx.2.2 ▸ hG, v, hm.2.1, hb, hm.2.2⟩
  · rintro ⟨⟨hx, hy, ho, hb⟩, hG, v, hv, hvb, hvr⟩
    have hm : Joint Ψ Φ ρ sup (x.1, v) := ⟨hx.1, hv, hvr⟩
    exact ⟨(x.1, v), ⟨rfl, ⟨hx.2.2.symm ▸ hG, hvb⟩, hx, hm⟩, ho, hb.trans hvb.symm, hm, hy⟩

theorem supply_edit_iff : Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) x y ↔
    (Joint Ψ Φ ρ sup x ∧ Joint Ψ Φ ρ sup y ∧ Op x.1 y.1 ∧ β y.2 = upd (β x.2)) ∧
      G (β x.2) (sup y.1) ∧ Completes Φ β ρ (β x.2) (sup y.1) := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨ho, hb, hx, hm⟩, hu, ⟨hG, hb'⟩, -, hy⟩
    dsimp only at hu hb hb' hG ho
    subst hu
    rw [hb] at hG hb'
    exact ⟨⟨hx, hy, ho, hb'⟩, hm.2.2 ▸ hG, v, hm.2.1, hb, hm.2.2⟩
  · rintro ⟨⟨hx, hy, ho, hb⟩, hG, v, hv, hvb, hvr⟩
    have hm : Joint Ψ Φ ρ sup (y.1, v) := ⟨hy.1, hv, hvr⟩
    exact ⟨(y.1, v), ⟨ho, hvb, hx, hm⟩, rfl, ⟨by dsimp only; rwa [hvb, hvr], by dsimp only; rwa [hvb]⟩, hm, hy⟩

theorem edit_supply_le_iff :
    Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) ≤ Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) ↔
      ∀ x y, Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) x y →
        G (β x.2) (sup y.1) ∧ Completes Φ β ρ (β x.2) (sup y.1) :=
  forall₂_congr fun _ _ => imp_congr_right fun h =>
    supply_edit_iff.trans (and_iff_right (edit_supply_iff.1 h).1)

theorem supply_edit_le_iff :
    Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) ≤ Comp (edit Ψ Φ β ρ sup G upd) (supply Ψ Φ β ρ sup Op) ↔
      ∀ x y, Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup G upd) x y →
        G (β x.2) (sup x.1) ∧ Completes Φ β ρ (upd (β x.2)) (sup x.1) :=
  forall₂_congr fun _ _ => imp_congr_right fun h =>
    edit_supply_iff.trans (and_iff_right (supply_edit_iff.1 h).1)

/-- The constitution of the receiver is whether its range is wide, and only a wide one has the high level `true`.  The
source goes from low to high, and the edit widens the range. -/
theorem edit_enables_supply :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id (fun _ _ => True) fun _ => true
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun u u' => u = false ∧ u' = true
    Comp e s (false, false, false) (true, true, true) ∧ ¬ Comp s e (false, false, false) (true, true, true) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

/-- As in `edit_enables_supply`, only a wide range has the high level.  The source goes from high to low, and the edit
narrows the range. -/
theorem supply_enables_edit :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id (fun _ _ => True) fun _ => false
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun u u' => u = true ∧ u' = false
    Comp s e (true, true, true) (false, false, false) ∧ ¬ Comp e s (true, true, true) (false, false, false) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

end Cascade.Histories.Time.EditAndSupply
