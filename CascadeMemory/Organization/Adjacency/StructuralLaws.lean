import Cascade.Alternatives
import CascadeMemory.Organization.Adjacency.Separation

/-!
# Adjacency laws written in the structural vocabulary

Suppose the laws of an input read only references and the organization: membership, components, edges and reach, but no
attribute and no existence.  That restriction alone gives no rule from the organization to the adjacency answer: over
every organization such a law and its negation get opposite determined answers (`structural_negation_opposite`).

Supply the laws themselves and what the descriptions refer to, and there is a rule, for every question in the same
vocabulary.  Two inputs that agree on number of descriptions, organization and laws, and whose admissible
interpretations realize the same reference functions, have the same answer, whatever their reports and constraints
(`semanticAnswer_eq_of_structural`).  The references may be open, and there may be no admissible interpretation.  Where
there is one and the references are the same in all of them, the answer is also determined
(`semanticAnswer_structural`).

So telling two things apart does not make them adjacent.  In both inputs of `no_org_invariant_rule` the two
descriptions have distinct referents, and the answers are opposite.  Nor does anything placed in the organization
supply the step, be it a further participant, a further whole, a shared member or an edge, since the separation holds
over every organization.  A supplied law, read at fixed references, does supply it, and such a law may be the one that
reads a shared member or an edge.  For wholes against supplied links see `Organization.Adjacency.ChoiceOfWholes`.

The inputs `mkI O φ` have no constraints, and the law body does not touch their admissible interpretations
(`admissible_mkI_iff`): it changes the answer with the organization and the interpretations fixed.
-/

set_option autoImplicit false

namespace Cascade.Organization.Adjacency
open Cascade

/-- Formulas whose atoms read only the references and the organization: no attribute and no existence.  A call of a law
passes, so the bodies of the laws are to be asked for separately. -/
def Structural : Fml → Bool
  | .not p => Structural p
  | .and p q | .or p q | .allQ p q | .someQ p q => Structural p && Structural q
  | .attrIs .. | .exists_ _ => false
  | _ => true

/-- `I` has an admissible interpretation, and in each of them the references are `ρ`. -/
def Refers (I : Input) (ρ : Nat → Option Nat) : Prop :=
  (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → W.ref = ρ

theorem fsem_structural (I : Input) {W W' : World} (h : W.ref = W'.ref) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml),
    (∀ l ∈ L, Structural l.body) → Structural φ → (fsem I W L env φ ↔ fsem I W' L env φ)
  | _, _, .tt, _, _ | _, _, .ff, _, _ | _, _, .denotes _, _, _ | _, _, .refIs _ _, _, _ | _, _, .coref _ _, _, _
  | _, _, .constituent _ _, _, _ | _, _, .member _ _, _, _ | _, _, .inComponent _ _ _, _, _
  | _, _, .reaches _ _ _, _, _ => by simp only [fsem, h]
  | _, _, .attrIs _ _ _, _, hφ | _, _, .exists_ _, _, hφ => by simp [Structural] at hφ
  | L, env, .not p, hL, hφ => by
    rw [fsem, fsem, fsem_structural I h L env p hL hφ]
  | L, env, .and p q, hL, hφ | L, env, .or p q, hL, hφ => by
    simp only [Structural, Bool.and_eq_true] at hφ
    rw [fsem, fsem, fsem_structural I h L env p hL hφ.1, fsem_structural I h L env q hL hφ.2]
  | L, env, .allQ p q, hL, hφ | L, env, .someQ p q, hL, hφ => by
    simp only [Structural, Bool.and_eq_true] at hφ
    simp only [fsem, fun x => fsem_structural I h L (x :: env) p hL hφ.1,
      fun x => fsem_structural I h L (x :: env) q hL hφ.2]
  | L, env, .law i args, hL, _ => by
    rw [Alternatives.fsem_law_iff, Alternatives.fsem_law_iff]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    have := (List.getElem?_eq_some_iff.1 hl).1
    exact fsem_structural I h (L.take i) _ l.body (fun l hl => hL l (List.mem_of_mem_take hl))
      (hL l (List.mem_of_getElem? hl))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp +arith)

variable {I J : Input} {q : Question} {ρ : Nat → Option Nat}

theorem semanticAnswer_structural (hL : ∀ l ∈ I.laws, Structural l.body) (hp : Structural q.presup)
    (hb : Structural q.body) (hI : Refers I ρ) {W : World} (hW : W.ref = ρ) :
    semanticAnswer I q = .determined (answerOf I q W) := by
  refine (semanticAnswer_determined_iff ..).2 ⟨hI.1, fun W' hW' => ?_⟩
  have h := (hI.2 W' hW').trans hW.symm
  rw [answerOf, answerOf, propext (fsem_structural I h _ _ _ hL hp), propext (fsem_structural I h _ _ _ hL hb)]

theorem semanticAnswer_eq_of_structural (hn : J.nDesc = I.nDesc) (ho : J.org = I.org) (hl : J.laws = I.laws)
    (hL : ∀ l ∈ I.laws, Structural l.body) (hp : Structural q.presup) (hb : Structural q.body)
    (h : ∀ ρ, (∃ W, Admissible J W ∧ W.ref = ρ) ↔ ∃ W, Admissible I W ∧ W.ref = ρ) :
    semanticAnswer J q = semanticAnswer I q := by
  have key : ∀ W W' : World, W.ref = W'.ref → answerOf J q W = answerOf I q W' := fun W W' e => by
    rw [answerOf, answerOf, hl, propext (fsem_congr I J hn ho ..), propext (fsem_congr I J hn ho W I.laws [] q.body),
      propext (fsem_structural I e _ _ _ hL hp), propext (fsem_structural I e _ _ _ hL hb)]
  have : ∀ a, PossibleAns J q a ↔ PossibleAns I q a := fun a =>
    ⟨fun ⟨W, hW, e⟩ => let ⟨W', h', r⟩ := (h _).1 ⟨W, hW, rfl⟩; ⟨W', h', by rw [← e, key W W' r.symm]⟩,
      fun ⟨W, hW, e⟩ => let ⟨W', h', r⟩ := (h _).2 ⟨W, hW, rfl⟩; ⟨W', h', by rw [← e, key W' W r]⟩⟩
  unfold semanticAnswer possSem
  congr 2 <;> exact decide_eq_decide.2 (this _)

theorem admissible_mkI_iff (O O' : Org) (φ ψ : Fml) (W : World) :
    Admissible (mkI O φ) W ↔ Admissible (mkI O' ψ) W :=
  ⟨fun h => ⟨h.dom, h.exist, by simp [mkI], h.rep⟩, fun h => ⟨h.dom, h.exist, by simp [mkI], h.rep⟩⟩

theorem refers_mkI (O : Org) (φ : Fml) : Refers (mkI O φ) W01.ref := by
  refine ⟨⟨W01, adm_W01 O φ⟩, fun W hW => funext fun d => ?_⟩
  have := hW.dom d
  rw [candOf_mkI] at this
  simp only [W01]
  split_ifs at this ⊢ <;> simpa using this

theorem structural_negation_opposite (O : Org) {φ : Fml} (h : Structural φ) :
    (semanticAnswer (mkI O φ) qAdj = .determined .yes ∧ semanticAnswer (mkI O (.not φ)) qAdj = .determined .no) ∨
      (semanticAnswer (mkI O φ) qAdj = .determined .no ∧ semanticAnswer (mkI O (.not φ)) qAdj = .determined .yes) := by
  rw [semanticAnswer_structural (by simpa [mkI]) rfl rfl (refers_mkI O φ) rfl,
    semanticAnswer_structural (by simpa [mkI]) rfl rfl (refers_mkI O (.not φ)) rfl,
    answer_eq, answer_eq, fsem, fsem_congr (mkI O φ) (mkI O (.not φ)) rfl rfl]
  split_ifs <;> simp

end Cascade.Organization.Adjacency
