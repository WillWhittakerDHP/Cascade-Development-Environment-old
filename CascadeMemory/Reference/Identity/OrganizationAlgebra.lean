import Cascade.Reference
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import CascadeMemory.Reference.Kinds.Existence
import CascadeMemory.Reference.Presentations.Counterexamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# The algebra of links and groupings, and a native bridge for designation

For undirected links among three parts:

* sets of links with union and intersection are Boolean coordinates with pointwise operations (`links_boolean`);
* the grouping of parts into connected wholes (`comp`) is an identification of parts (`comp_eqv`), and every
  identification is the grouping of some links (`comp_surjective`);
* grouping carries union to the merge of identifications (`comp_join`) and does not carry intersection to their common
  refinement (`comp_not_meet`).  Merge and common refinement have no injective encoding into a distributive lattice
  (`Language.Identifications.DistributiveEncoding.no_distributive_encoding`).

For the input `I1`, with one description and the candidates `0`, `1` and nothing, every dual-domain case gives an
admissible native world whose reference is the inner restriction of designation (`toWorld_admissible`).  Designating
an absent candidate `0` and designating nothing give the same native world (`toWorld_forgets_absent_designation`), and
the reference of every admissible native world is the inner restriction of some designation (`native_ref_is_inner`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.OrganizationAlgebra

open Cascade Cascade.Answer Cascade.Family
open Designation.Change Kinds.DegreesOfFreedom Kinds.Existence
open Presentations.DependentCarrier Presentations.Counterexamples

/-! ## Links and groupings of three parts -/

section Org

/-- The three potential undirected links among parts `0, 1, 2`: `01`, `02`, `12`. -/
abbrev Links := Fin 3 → Bool

/-- The index of the potential link between two distinct parts. -/
def eidx (i j : Fin 3) : Option (Fin 3) :=
  (![![none, some 0, some 1], ![some 0, none, some 2], ![some 1, some 2, none]] : Fin 3 → Fin 3 → Option (Fin 3)) i j

/-- Adjacency under a link set. -/
def adj (E : Links) (i j : Fin 3) : Bool :=
  match eidx i j with
  | none => false
  | some e => E e

/-- The grouping into connected wholes: whether two parts are joined by a path of links. -/
def comp (E : Links) : Kinds.DegreesOfFreedom.Flags := fun i j =>
  decide (i = j) || adj E i j || (adj E i 0 && adj E 0 j) || (adj E i 1 && adj E 1 j) || (adj E i 2 && adj E 2 j)

/-- Union and intersection of link sets. -/
def lor (E F : Links) : Links := fun e => E e || F e
def land (E F : Links) : Links := fun e => E e && F e

theorem links_boolean :
    Function.Injective (fun E : Links => E) ∧ (∀ E F : Links, lor E F = E ⊔ F) ∧ ∀ E F : Links, land E F = E ⊓ F :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem comp_eqv : ∀ E : Links, isEqv (comp E) := by decide

theorem comp_join : ∀ E F : Links, comp (lor E F) = joinF (comp E) (comp F) := by decide

theorem comp_not_meet : ∃ E F : Links, comp (land E F) ≠ meetF (comp E) (comp F) :=
  ⟨![true, false, true], ![false, true, false], by decide⟩

set_option maxRecDepth 100000 in
theorem comp_surjective : ∀ R : Kinds.DegreesOfFreedom.Flags, isEqv R → ∃ E : Links, comp E = R := by
  intro R hR
  refine ⟨![R 0 1, R 0 2, R 1 2], ?_⟩
  revert R
  decide


end Org

/-! ## A native bridge for dual-domain designation -/

section Bridge

/-- One description whose candidates are bearers `0`, `1` and nothing. -/
def I1 : Reference.InputA := ⟨1, [[some 0, some 1, none]], [], [], [], []⟩

/-- The native world of a dual-domain case: description `0` refers to the inner restriction of its designation. -/
def toWorld (w : DualCase (Fin 2)) : World where
  ref d := if d = 0 then (innerRef w).map Fin.val else none
  ex b := if h : b < 2 then w.ex ⟨b, h⟩ else false
  val _ _ := false

theorem innerRef_ex (w : DualCase (Fin 2)) {c : Fin 2} (h : innerRef w = some c) : w.ex c = «true» :=
  toRefCase_lawful w c h

theorem toWorld_admissible (A : Reference.Atoms) (w : DualCase (Fin 2)) : Reference.AdmissibleA A I1 (toWorld w) := by
  refine ⟨fun d => ?_, fun d b hd hr => ?_, fun c hc => by simp [I1] at hc, fun r hr => by simp [I1] at hr⟩
  · by_cases h0 : d = 0
    · subst h0
      simp only [toWorld, ite_true, Reference.InputA.candOf, I1]
      cases h : innerRef w with
      | none => simp
      | some c => fin_cases c <;> simp
    · have : ¬ d < 1 := by omega
      simp [toWorld, h0, Reference.InputA.candOf, I1, this]
  · have h0 : d = 0 := by simp [I1] at hd; omega
    subst h0
    simp only [toWorld, ite_true] at hr
    cases h : innerRef w with
    | none => simp [h] at hr
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hr
      subst hr
      simp [toWorld, c.isLt, innerRef_ex w h]

theorem toWorld_forgets_absent_designation (w : DualCase (Fin 2)) (h0 : w.ex 0 = false) :
    toWorld { w with desig := some 0 } = toWorld { w with desig := none } := by
  simp [toWorld, innerRef, Option.filter, h0]

theorem native_ref_is_inner (A : Reference.Atoms) (W : World) (hW : Reference.AdmissibleA A I1 W) :
    ∃ w : DualCase (Fin 2), (toWorld w).ref 0 = W.ref 0 ∧ ∀ b < 2, (toWorld w).ex b = W.ex b := by
  have hdom := hW.dom 0
  simp only [Reference.InputA.candOf, I1, show (0 : Nat) < 1 from by omega, ite_true, List.getD_cons_zero,
    List.mem_cons, List.mem_nil_iff, or_false] at hdom
  let exF : Fin 2 → Bool := fun c => W.ex c.val
  rcases hdom with h | h | h
  · refine ⟨⟨some 0, exF, fun _ => false⟩, ?_, fun b hb => by simp [toWorld, hb, exF]⟩
    have he : W.ex 0 = «true» := hW.exist 0 0 (by simp [I1]) h
    simp [toWorld, innerRef, exF, he, h]
  · refine ⟨⟨some 1, exF, fun _ => false⟩, ?_, fun b hb => by simp [toWorld, hb, exF]⟩
    have he : W.ex 1 = «true» := hW.exist 0 1 (by simp [I1]) h
    simp [toWorld, innerRef, exF, he, h]
  · exact ⟨⟨none, exF, fun _ => false⟩, by simp [toWorld, innerRef, h], fun b hb => by simp [toWorld, hb, exF]⟩

end Bridge

end Cascade.Reference.Identity.OrganizationAlgebra
