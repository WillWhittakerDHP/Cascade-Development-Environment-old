import CascadeMemory.Inquiry.Revision.Acts

/-!
# Withdrawal computed from justifications

A `JInquiry` keeps a justification structure, as in truth maintenance (Doyle, de Kleer), and acts edit only an
environment of asserted entries.  A node is in when it is asserted or when every antecedent of one of its
justifications is in (`In`).

* A node is in after a withdrawal exactly when some part of the environment that avoids the withdrawn entries derives
  it (`in_diff_iff`).  If the environment is finite, it is enough to look at the minimal environments that derive the
  node, which are its label (`in_iff_minimal_environment`, `in_diff_iff_minimal_environment`).
* When the nodes that are in form a finite set, an exclusion survives a withdrawal exactly when one of its supports
  consists of nodes still in (`exclusion_survives_iff_labels`).
* The environment left by objections under a policy is that left by withdrawing the entries the policy does not keep
  (`objection_is_withdrawal`).
* A conclusion justified by each of two sources survives withdrawing either and falls when both go
  (`Examples.Alternatives.alternative_support`).
* With a copy as a derived node and an independent report as an asserted one, withdrawing the original reopens the
  question in the first case and not in the second (`Examples.Copy.copy_vs_independent`).  An upheld objection to the
  original removes its copy too (`Examples.Copy.upheld_objection_removes_copy`).  Admitting the original
  again after its withdrawal restores the copy (`Examples.Copy.readmit_restores_copy`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

open Cascade.Answer Cascade.Family

variable {M Tok : Type}

/-- Entries with contents and justifications: each node has a set of justifications, each a set of antecedents.  The
contents of the antecedents need not imply that of the node (`derivation_unsound_incomplete`). -/
structure JInquiry (M Tok : Type) where
  base : Set M
  content : Tok → M → Prop
  just : Tok → Set (Set Tok)

/-- The closure of `E` under the justifications `just`: the least set that contains `E` and every node all of whose
antecedents, in one of its justifications, it contains.  Nodes outside `E` whose only justifications are by each other
are not in it. -/
inductive Derives (just : Tok → Set (Set Tok)) (E : Set Tok) : Tok → Prop
  | asserted {t : Tok} : t ∈ E → Derives just E t
  | derived {t : Tok} {A : Set Tok} : A ∈ just t → (∀ s ∈ A, Derives just E s) → Derives just E t

theorem Derives.mono {just : Tok → Set (Set Tok)} {E E' : Set Tok} {t : Tok} (ht : Derives just E t) (h : E ⊆ E') :
    Derives just E' t := by
  induction ht with
  | asserted hm => exact .asserted (h hm)
  | derived hA _ ih => exact .derived hA ih

/-- A node is in under the environment `E` of asserted entries: it is in the closure of `E` under the justifications,
whatever the contents. -/
abbrev In (J : JInquiry M Tok) (E : Set Tok) : Tok → Prop := Derives J.just E

/-- The admitted family under an environment. -/
def fam (J : JInquiry M Tok) (E : Set Tok) : Set M := Cascade.Support.fam J.base J.content {t | In J E t}

theorem fam_anti_env (J : JInquiry M Tok) {E E' : Set Tok} (h : E ⊆ E') : fam J E' ⊆ fam J E :=
  Cascade.Support.fam_anti fun _ ht => ht.mono h

theorem in_diff_iff (J : JInquiry M Tok) (E W : Set Tok) (t : Tok) :
    In J (E \ W) t ↔ ∃ E' ⊆ E, Disjoint E' W ∧ In J E' t := by
  constructor
  · intro h; exact ⟨E \ W, fun u hu => hu.1, Set.disjoint_left.2 fun u hu hw => hu.2 hw, h⟩
  · rintro ⟨E', hE', hd, h⟩
    exact h.mono fun u hu => ⟨hE' hu, Set.disjoint_left.1 hd hu⟩

theorem in_iff_minimal_environment (J : JInquiry M Tok) {E : Set Tok} (hE : E.Finite) (t : Tok) :
    In J E t ↔ ∃ L ⊆ E, Minimal (fun L => In J L t) L := by
  refine ⟨fun h => ?_, fun ⟨L, hL, h⟩ => h.prop.mono hL⟩
  obtain ⟨L, hL, hm⟩ := (hE.finite_subsets.inter_of_left {L | In J L t}).exists_le_minimal ⟨Set.Subset.rfl, h⟩
  exact ⟨L, hL, hm.prop.2, fun L' h' hl => hm.le_of_le ⟨hl.trans hL, h'⟩ hl⟩

theorem in_diff_iff_minimal_environment (J : JInquiry M Tok) {E : Set Tok} (hE : E.Finite) (W : Set Tok) (t : Tok) :
    In J (E \ W) t ↔ ∃ L ⊆ E, Minimal (fun L => In J L t) L ∧ Disjoint L W := by
  rw [in_iff_minimal_environment J hE.sdiff]
  simp only [Set.subset_sdiff, and_assoc, and_comm (a := Disjoint _ _)]

theorem exclusion_survives_iff_labels {A : Type} [DecidableEq Tok] (J : JInquiry M Tok) (E : Set Tok)
    (C : Finset Tok) (hC : {t | In J E t} = ↑C) (q : M → A) (X : Set A) (W : Set Tok) :
    Cascade.Support.Excludes J.base J.content q X {t | In J (E \ W) t} ↔
      ∃ S, Cascade.Support.IsSupport J.base J.content q X ↑C S ∧ ∀ s ∈ S, In J (E \ W) s := by
  classical
  have e : {t | In J (E \ W) t} = ↑(C.filter fun t => In J (E \ W) t) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have : t ∈ {t | In J E t} := h.mono fun u hu => hu.1
      rw [hC] at this; exact_mod_cast this
    · exact fun h => h.2
  rw [e, Cascade.Support.recorded_iff_support C _ (Finset.filter_subset _ _)]
  constructor
  · rintro ⟨S, hS, hSR⟩
    exact ⟨S, hS, fun s hs => (Finset.mem_filter.1 (hSR hs)).2⟩
  · rintro ⟨S, hS, hav⟩
    exact ⟨S, hS, fun s hs => Finset.mem_filter.2 ⟨by exact_mod_cast hS.1 hs, hav s hs⟩⟩

/-! ## Objections -/

/-- The environment left by objections under a policy. -/
def envObj (E : Set Tok) (obj : Tok → Revision.Status) (skeptical : Bool) : Set Tok :=
  {t | t ∈ E ∧ keeps skeptical (obj t)}

theorem objection_is_withdrawal (E : Set Tok) (obj : Tok → Revision.Status) (skeptical : Bool) :
    envObj E obj skeptical = E \ {t | ¬ keeps skeptical (obj t)} := by
  ext t; simp [envObj]

/-! ## Worked examples -/

namespace Examples.Alternatives

/-- Two sources `0`, `1`; a conclusion `2` justified by either. -/
def J : JInquiry Bool (Fin 3) :=
  ⟨Set.univ, fun t m => t = 2 → m = true, fun t => if t = 2 then {{0}, {1}} else ∅⟩

theorem in_two_iff (E : Set (Fin 3)) (h2 : (2 : Fin 3) ∉ E) : In J E 2 ↔ (0 ∈ E ∨ 1 ∈ E) := by
  have base : ∀ s : Fin 3, s ≠ 2 → (In J E s ↔ s ∈ E) := by
    intro s hs
    constructor
    · intro h
      cases h with
      | asserted hm => exact hm
      | derived hA _ => simp [J, hs] at hA
    · exact .asserted
  constructor
  · intro h
    cases h with
    | asserted hm => exact absurd hm h2
    | derived hA hall =>
      simp only [J, if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl
      · exact Or.inl ((base 0 (by decide)).1 (hall 0 rfl))
      · exact Or.inr ((base 1 (by decide)).1 (hall 1 rfl))
  · rintro (h | h)
    · exact .derived (A := {0}) (by simp [J]) fun s hs => by
        rw [Set.mem_singleton_iff] at hs; subst hs; exact .asserted h
    · exact .derived (A := {1}) (by simp [J]) fun s hs => by
        rw [Set.mem_singleton_iff] at hs; subst hs; exact .asserted h

theorem alternative_support :
    In J ({0, 1} \ {0}) 2 ∧ In J ({0, 1} \ {1}) 2 ∧ ¬ In J ({0, 1} \ {0, 1}) 2 := by
  refine ⟨(in_two_iff _ (by simp)).2 (Or.inr (by simp)), (in_two_iff _ (by simp)).2 (Or.inl (by simp)), ?_⟩
  rw [in_two_iff _ (by simp)]; simp

end Examples.Alternatives

namespace Examples.Copy

/-- Entry `0` says "it leaks"; `1` says the same.  As a copy, `1` is a derived node justified by `0`; as an
independent report it is asserted. -/
def copyJ : JInquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun t => if t = 1 then {{0}} else ∅⟩
def indepJ : JInquiry Bool (Fin 2) := ⟨Set.univ, fun _ m => m = true, fun _ => ∅⟩

theorem in_copy_iff (E : Set (Fin 2)) (t : Fin 2) : In copyJ E t ↔ t ∈ E ∨ (t = 1 ∧ (0 : Fin 2) ∈ E) := by
  constructor
  · intro h
    induction h with
    | asserted hm => exact Or.inl hm
    | @derived t A hA _ ih =>
      by_cases ht : t = 1
      · subst ht
        simp only [copyJ, if_true, Set.mem_singleton_iff] at hA
        subst hA
        rcases ih 0 rfl with h | ⟨h, -⟩
        · exact Or.inr ⟨rfl, h⟩
        · exact absurd h (by decide)
      · simp [copyJ, ht] at hA
  · rintro (h | ⟨rfl, h⟩)
    · exact .asserted h
    · exact .derived (A := {0}) (by simp [copyJ]) fun s hs => by
        rw [Set.mem_singleton_iff] at hs; subst hs; exact .asserted h

theorem in_indep_iff (E : Set (Fin 2)) (t : Fin 2) : In indepJ E t ↔ t ∈ E := by
  constructor
  · intro h; cases h with
    | asserted hm => exact hm
    | derived hA _ => simp [indepJ] at hA
  · exact .asserted

theorem copy_vs_independent :
    fam copyJ {0} = {true} ∧ fam indepJ {0, 1} = {true} ∧
      fam copyJ ({0} \ {0}) = Set.univ ∧ fam indepJ ({0, 1} \ {0}) = {true} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m <;>
    simp only [fam, Cascade.Support.fam, copyJ, indepJ, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
  · constructor
    · intro h; exact h 0 (.asserted rfl)
    · rintro rfl _ _; rfl
  · constructor
    · intro h; exact h 0 (.asserted (by simp))
    · rintro rfl _ _; rfl
  · simp only [iff_true]
    intro p hp
    exfalso
    have := (in_copy_iff ({0} \ {0}) p).1 hp
    simp at this
  · constructor
    · intro h; exact h 1 ((in_indep_iff _ _).2 (by simp))
    · rintro rfl _ _; rfl

theorem upheld_objection_removes_copy :
    fam copyJ (envObj {0} (fun t => if t = 0 then .upheld else .none) true) = Set.univ := by
  rw [objection_is_withdrawal]
  have : ({0} : Set (Fin 2)) \ {t | ¬ keeps true (if t = 0 then Status.upheld else Status.none)} =
      {0} \ {0} := by
    ext t; by_cases h : t = 0 <;> simp [h, keeps]
  rw [this]
  exact copy_vs_independent.2.2.1

theorem readmit_restores_copy : fam copyJ (insert 0 ({0} \ {0})) = fam copyJ {0} := by
  rw [Set.insert_sdiff_self_of_mem (Set.mem_singleton 0)]

end Examples.Copy

end Cascade.Inquiry.Revision.Justification
