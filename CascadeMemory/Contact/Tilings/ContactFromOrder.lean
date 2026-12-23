import Cascade.Language.Preservation
import CascadeMemory.Contact.Tilings.Contact

/-!
# Contact in a tiling is definable from the tile order, but not positively

In a tiling two tiles meet exactly when they are equal or consecutive (`IsTiling.meets_iff_adj`).  One formula in the
strict order says so for every number of tiles (`contact_definable`), and no positive existential formula does
(`contact_not_posEx`): a tile inserted between two consecutive ones keeps their order and ends their contact.
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings

open Cascade.Language

/-- One sort, one binary relation symbol. -/
def orderSig : Signature := ⟨Unit, Unit, fun _ => [(), ()]⟩

/-- The strict order of `n + 1` tiles. -/
def tileOrder (n : ℕ) : Interp orderSig (Fin (n + 1)) :=
  ⟨fun _ => Set.univ, fun _ => none, fun _ es => ∃ i j, es = [i, j] ∧ i < j⟩

/-- Variables `0` and `1` name the tiles `i` and `j`. -/
def tilePair {n : ℕ} (i j : Fin (n + 1)) : Assign (Fin (n + 1)) :=
  fun x => if x = 0 then some i else if x = 1 then some j else none

theorem contact_definable : ∃ φ : Formula orderSig, ∀ (n : ℕ) (i j : Fin (n + 1)),
    sat (tileOrder n) (tilePair i j) φ ↔ Adj i j := by
  let lt (x y : ℕ) : Formula orderSig := .rel () [.var x, .var y]
  refine ⟨.all 2 () (.not (.or (.and (lt 0 2) (lt 2 1)) (.and (lt 1 2) (lt 2 0)))), fun n i j => ?_⟩
  have : sat (tileOrder n) (tilePair i j) (.all 2 () (.not (.or (.and (lt 0 2) (lt 2 1)) (.and (lt 1 2) (lt 2 0))))) ↔
      ∀ z, ¬ ((i < z ∧ z < j) ∨ (j < z ∧ z < i)) := by
    simp [lt, sat, tileOrder, tilePair, Term.evalList, Term.eval, Function.update]
  rw [this, Adj]
  constructor
  · intro h
    by_contra hc
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h ⟨i + 1, by omega⟩ (.inl ⟨by simp [Fin.lt_def], by simp only [Fin.lt_def] at *; omega⟩)
    · exact hc (.inl hij)
    · exact h ⟨j + 1, by omega⟩ (.inr ⟨by simp [Fin.lt_def], by simp only [Fin.lt_def] at *; omega⟩)
  · rintro h z hz
    simp only [Fin.lt_def, Fin.ext_iff] at *
    omega

theorem contact_not_posEx : ¬ ∃ φ : Formula orderSig, φ.PosEx ∧ ∀ (n : ℕ) (i j : Fin (n + 1)),
    sat (tileOrder n) (tilePair i j) φ ↔ Adj i j := by
  rintro ⟨φ, hφ, h⟩
  let e : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2
  let f : Hom (tileOrder 1) (tileOrder 2) := ⟨e, fun _ _ _ => trivial, by simp [tileOrder], by
    rintro _ _ ⟨i, j, rfl, hij⟩; exact ⟨e i, e j, rfl, by revert i j; decide⟩⟩
  have h1 := f.sat_of_posEx φ _ hφ ((h 1 0 1).2 (.inr (.inl rfl)))
  have : mapAssign f.toFun (tilePair (0 : Fin 2) 1) = tilePair (0 : Fin 3) 2 := by
    funext x; simp only [mapAssign, tilePair]; split_ifs <;> rfl
  rw [this, h 2 0 2] at h1
  simp [Adj] at h1

end Cascade.Contact.Tilings
