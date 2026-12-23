import Cascade.Language.Preservation
import CascadeMemory.Contact.Tilings.Contact

/-!
# Contact in a tiling is definable from the tile order, but not existentially

In a tiling two tiles meet exactly when they are equal or consecutive (`IsTiling.meets_iff_adj`).  One universal formula in
the strict order says so for every number of tiles (`contact_definable`).  No existential formula does, even with negated
atoms (`contact_not_existential`), hence no positive existential one (`contact_not_posEx`): a tile inserted between two
consecutive ones keeps their order and ends their contact.  Existential formulas are carried forward by every homomorphism
that is injective and reflects names and relations (`Hom.sat_of_existential`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} {E E' : Type}

/-- No quantifier. -/
def Formula.QuantifierFree : Formula σ → Prop
  | .not φ => QuantifierFree φ
  | .and φ ψ | .or φ ψ => QuantifierFree φ ∧ QuantifierFree ψ
  | .ex .. | .all .. => False
  | _ => True

/-- No universal quantifier, and negation only of quantifier-free formulas.  Existential quantifiers in front of a
quantifier-free formula are the prenex case. -/
def Formula.Existential : Formula σ → Prop
  | .not φ => φ.QuantifierFree
  | .and φ ψ | .or φ ψ => Existential φ ∧ Existential ψ
  | .ex _ _ φ => Existential φ
  | .all .. => False
  | _ => True

theorem Formula.PosEx.existential {φ : Formula σ} (h : φ.PosEx) : φ.Existential := by
  induction φ with
  | and p q hp hq | or p q hp hq => exact ⟨hp h.1, hq h.2⟩
  | ex x s p hp => exact hp h
  | not | all => exact h.elim
  | _ => trivial

namespace Hom

variable {I : Interp σ E} {J : Interp σ E'} (f : Hom I J) (hf : Function.Injective f.toFun)
  (hc : ∀ c, I.const c = none → J.const c = none) (hr : ∀ r es, J.holds r (es.map f.toFun) → I.holds r es)
include hf hc hr

theorem sat_iff_of_quantifierFree {φ : Formula σ} (h : φ.QuantifierFree) (ρ : Assign E) :
    sat I ρ φ ↔ sat J (mapAssign f.toFun ρ) φ := by
  have ev (t : Term) : t.eval J (mapAssign f.toFun ρ) = (t.eval I ρ).map f.toFun := by
    cases e : t.eval I ρ with
    | some a => exact f.eval_some e
    | none => cases t with
      | var x => simp only [Term.eval] at e; simp [Term.eval, mapAssign, e]
      | const c => exact hc c e
  have evl (ts : List Term) :
      Term.evalList J (mapAssign f.toFun ρ) ts = (Term.evalList I ρ ts).map (List.map f.toFun) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [Term.evalList, ev, ih]; cases t.eval I ρ <;> cases Term.evalList I ρ ts <;> rfl
  induction φ with
  | tt | ff => rfl
  | not p ih => exact not_congr (ih h)
  | and p q i j => exact and_congr (i h.1) (j h.2)
  | or p q i j => exact or_congr (i h.1) (j h.2)
  | rel r ts =>
    refine ⟨f.sat_of_posEx _ ρ trivial, ?_⟩
    simp only [sat_rel_iff, evl, Option.map_eq_some_iff]
    rintro ⟨_, ⟨es, h1, rfl⟩, h2⟩; exact ⟨es, h1, hr r es h2⟩
  | eq t u =>
    refine ⟨f.sat_of_posEx _ ρ trivial, ?_⟩
    simp only [sat_eq_iff, ev, Option.map_eq_some_iff]
    rintro ⟨_, ⟨x, h1, rfl⟩, y, h2, h3⟩; exact ⟨x, h1, hf h3 ▸ h2⟩
  | ex | all => exact h.elim

theorem sat_of_existential {φ : Formula σ} (h : φ.Existential) (ρ : Assign E) :
    sat I ρ φ → sat J (mapAssign f.toFun ρ) φ := by
  induction φ generalizing ρ with
  | not p => exact (f.sat_iff_of_quantifierFree hf hc hr (φ := .not p) h ρ).1
  | and p q i j => exact And.imp (i h.1 ρ) (j h.2 ρ)
  | or p q i j => exact Or.imp (i h.1 ρ) (j h.2 ρ)
  | ex x s p ih =>
    rintro ⟨a, h1, h2⟩
    exact ⟨f.toFun a, f.dom s a h1, by rw [← mapAssign_update]; exact ih h _ h2⟩
  | all => exact h.elim
  | _ => exact f.sat_of_posEx _ ρ trivial

end Hom

end Cascade.Language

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

theorem contact_definable : ∃ φ : Formula orderSig, φ.QuantifierFree ∧ ∀ (n : ℕ) (i j : Fin (n + 1)),
    sat (tileOrder n) (tilePair i j) (.all 2 () φ) ↔ Adj i j := by
  let lt (x y : ℕ) : Formula orderSig := .rel () [.var x, .var y]
  refine ⟨.not (.or (.and (lt 0 2) (lt 2 1)) (.and (lt 1 2) (lt 2 0))), ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
    fun n i j => ?_⟩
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

theorem contact_not_existential : ¬ ∃ φ : Formula orderSig, φ.Existential ∧ ∀ (n : ℕ) (i j : Fin (n + 1)),
    sat (tileOrder n) (tilePair i j) φ ↔ Adj i j := by
  rintro ⟨φ, hφ, h⟩
  let e : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2
  have lt : ∀ i j, i < j ↔ e i < e j := by decide
  let f : Hom (tileOrder 1) (tileOrder 2) := ⟨e, fun _ _ _ => trivial, by simp [tileOrder], by
    rintro _ _ ⟨i, j, rfl, hij⟩; exact ⟨e i, e j, rfl, (lt i j).1 hij⟩⟩
  have h1 := f.sat_of_existential (show Function.Injective e by decide) (fun _ _ => rfl) (by
    rintro _ es ⟨i, j, h2, h3⟩
    match es, h2 with
    | [a, b], h2 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨a, b, rfl, (lt a b).2 h3⟩) hφ _ ((h 1 0 1).2 (.inr (.inl rfl)))
  have : mapAssign f.toFun (tilePair (0 : Fin 2) 1) = tilePair (0 : Fin 3) 2 := by
    funext x; simp only [mapAssign, tilePair]; split_ifs <;> rfl
  rw [this, h 2 0 2] at h1
  simp [Adj] at h1

theorem contact_not_posEx : ¬ ∃ φ : Formula orderSig, φ.PosEx ∧ ∀ (n : ℕ) (i j : Fin (n + 1)),
    sat (tileOrder n) (tilePair i j) φ ↔ Adj i j :=
  fun ⟨φ, hφ, h⟩ => contact_not_existential ⟨φ, hφ.existential, h⟩

end Cascade.Contact.Tilings
