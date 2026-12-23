import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic
import Cascade.EndToEndCost
import Combined.Public

/-!
# Settling every gate that is settled

A list of literals entails a gate exactly when a propositional formula computed from them is a tautology
(`entails_iff_tautology`), and a conjunctive normal form is unsatisfiable exactly when the negation of a gate computed
from it holds in every interpretation (`cnfGate_unsat`).  Both translations are linear in size, so deciding whether
literals settle a gate is propositional validity, and a complete check is polynomial only if P = NP.  Only the
equivalences are proved here.

`settle` is a complete check against all the admitted premises of an input, not only its literals: it asks the
reference evaluator each gate as a question.  On a well-formed input it settles a gate about declared descriptions
exactly when some interpretation is admissible and the gate has one value in all of them (`settle_eq_some_iff`), and
settling edges by it changes no bounded route (`exactOp`).  The operations the evaluator reports for each question it
answers are at most `Reference.boundPolar` (`Reference.runStats_ops_le`); that counter covers the frontier phase of the
search and not the ordering before it.
-/

set_option autoImplicit false

namespace Cascade.Ops.ExactSettlement

open Prep _root_.Reduce Std.Tactic.BVDecide

/-- The propositional formula of a gate: `inl d` says that description `d` refers, and `inr (a, d)` that attribute `a`
of its referent is true.  So the gate atoms for the two values of `a` at `d` are not
independent variables. -/
def toBool : Prep.Gate → BoolExpr (ℕ ⊕ ℕ × ℕ)
  | .always => .const true
  | .attr a d v => .gate .and (.literal (.inl d)) (.gate .beq (.literal (.inr (a, d))) (.const v))
  | .not g => .not (toBool g)
  | .and g h => .gate .and (toBool g) (toBool h)
  | .or g h => .gate .or (toBool g) (toBool h)

/-- The gate that says what a literal says. -/
def litGate (l : Lit) : Prep.Gate := if l.pos then .attr l.a l.d l.v else .not (.attr l.a l.d l.v)

theorem eval_toBool {W : World} {s : ℕ ⊕ ℕ × ℕ → Bool} (h1 : ∀ d, s (.inl d) = (W.ref d).isSome)
    (h2 : ∀ a d b, W.ref d = some b → s (.inr (a, d)) = W.val a b) (g : Prep.Gate) :
    (toBool g).eval s = true ↔ g.Holds W := by
  induction g with
  | always => simp [toBool, Gate.Holds]
  | attr a d v =>
    cases h : W.ref d with
    | none => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, h1, h]
    | some b => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, h1, h, h2 a d b h]
  | not g ih => simp [toBool, Prep.Gate.Holds, ← ih]
  | and g h ihg ihh => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, ihg, ihh]
  | or g h ihg ihh => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, ihg, ihh]

theorem entails_iff_tautology {K : List Lit} {g : Prep.Gate} : (∀ W, (∀ l ∈ K, l.Holds W) → g.Holds W) ↔
    ∀ s, (toBool (K.foldr (fun l h => .or (.not (litGate l)) h) g)).eval s = true := by
  have key W : (K.foldr (fun l h => .or (.not (litGate l)) h) g).Holds W ↔ ((∀ l ∈ K, l.Holds W) → g.Holds W) := by
    induction K with
    | nil => simp
    | cons l K ih =>
      have : (litGate l).Holds W ↔ l.Holds W := by
        rcases l with ⟨a, d, v, _ | _⟩ <;> simp [litGate, Prep.Gate.Holds, Lit.Holds]
      simp only [List.foldr_cons, Prep.Gate.Holds, ih, this, List.forall_mem_cons]
      tauto
  simp only [← key]
  constructor
  · intro h s
    exact (eval_toBool (W := ⟨fun d => if s (.inl d) then some d else none, fun _ => true, fun a d => s (.inr (a, d))⟩)
      (fun d => by cases h : s (.inl d) <;> simp [h]) (fun a d b hb => by simp at hb; rw [hb.2]) _).2 (h _)
  · intro h W
    exact (eval_toBool (s := Sum.elim (fun d => (W.ref d).isSome) fun p => (W.ref p.2).elim false (W.val p.1))
      (fun _ => rfl) (fun a d b hb => by simp [hb]) _).1 (h _)

/-- A conjunctive normal form as a gate: variable `i` says that description `0` refers and attribute `i` of its referent
is true. -/
def cnfGate (f : List (List (ℕ × Bool))) : Prep.Gate :=
  f.foldr (fun c g => .and (c.foldr (fun l h => .or (litGate ⟨l.1, 0, true, l.2⟩) h) (.not .always)) g) .always

theorem cnfGate_unsat {f : List (List (ℕ × Bool))} :
    (∀ W, (Prep.Gate.not (cnfGate f)).Holds W) ↔ ¬ ∃ s : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, s l.1 = l.2 := by
  have key {W : World} {s : ℕ → Bool} (h : ∀ i, (Prep.Gate.attr i 0 true).Holds W ↔ s i = true) :
      (cnfGate f).Holds W ↔ ∀ c ∈ f, ∃ l ∈ c, s l.1 = l.2 := by
    have hc (c : List (ℕ × Bool)) : (c.foldr (fun l h => Prep.Gate.or (litGate ⟨l.1, 0, true, l.2⟩) h)
        (.not .always)).Holds W ↔ ∃ l ∈ c, s l.1 = l.2 := by
      induction c with
      | nil => simp [Prep.Gate.Holds]
      | cons l c ih =>
        have : (litGate ⟨l.1, 0, true, l.2⟩).Holds W ↔ s l.1 = l.2 := by
          rcases l with ⟨i, _ | _⟩
          · simpa [litGate, Prep.Gate.Holds] using not_congr (h i)
          · simpa [litGate] using h i
        rw [List.foldr_cons, Prep.Gate.Holds, ih, this, List.exists_mem_cons_iff]
    unfold cnfGate
    induction f with
    | nil => simp [Prep.Gate.Holds]
    | cons c f ih =>
      exact (and_congr (hc c) ih).trans
        (List.forall_mem_cons (p := fun c : List (ℕ × Bool) => ∃ l ∈ c, s l.1 = l.2)).symm
  constructor
  · rintro h ⟨s, hs⟩
    exact h ⟨fun _ => some 0, fun _ => true, fun a _ => s a⟩ ((key (by simp [Prep.Gate.Holds])).2 hs)
  · classical
    exact fun h W hW => h ⟨fun i => decide ((Prep.Gate.attr i 0 true).Holds W),
      (key fun i => decide_eq_true_iff.symm).1 hW⟩

/-- The value the reference evaluator finds for a gate, if it finds one. -/
def settle (I : Input) (g : Prep.Gate) : Option Bool :=
  match Reference.run I (.polar ⟨.tt, g.toFml⟩) none with
  | .verdict (.determined .yes) => some true
  | .verdict (.determined .no) => some false
  | _ => none

theorem semanticAnswer_gate {I : Input} {g : Prep.Gate} {b : Bool} :
    semanticAnswer I ⟨.tt, g.toFml⟩ = .determined (if b then .yes else .no) ↔
      (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → (g.Holds W ↔ b = true) := by
  rw [semanticAnswer_determined_iff]
  refine and_congr_right fun _ => forall₂_congr fun W _ => ?_
  by_cases h : g.Holds W <;> cases b <;> simp [answerOf, fsem_tt, Prep.Gate.fsem_toFml, h]

theorem settle_run {I : Input} {g : Prep.Gate} {b : Bool} : settle I g = some b ↔
    Reference.run I (.polar ⟨.tt, g.toFml⟩) none = .verdict (.determined (if b then .yes else .no)) := by
  unfold settle
  split <;> cases b <;> simp_all

theorem settle_eq_some_iff {I : Input} {g : Prep.Gate} {b : Bool} (hI : I.checkWF = true)
    (hg : ∀ d ∈ g.descs, d < I.nDesc) :
    settle I g = some b ↔ (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → (g.Holds W ↔ b = true) := by
  have hq : I.checkQ ⟨.tt, g.toFml⟩ = true := by
    simpa [Input.checkQ, Input.fmlOK] using Combined.Public.fmlOK_gate I _ _ g hg
  rw [settle_run, Reference.run_eq_semanticAnswer I _ hI hq, Outcome.verdict.injEq, semanticAnswer_gate]

/-- Delete the edges whose gate `s` settles false, and ungate those it settles true. -/
def resolve (s : Prep.Gate → Option Bool) (es : List GEdge) : List GEdge :=
  es.filterMap fun e => match s e.gate with
    | some false => none
    | some true => some ⟨e.src, e.dst, .always⟩
    | none => some e

theorem gwalk_of_active {W : World} {n k : ℕ} {es es' : List GEdge} {a z : Fin n}
    (h : ∀ e ∈ es, e.gate.Holds W → ∃ e' ∈ es', e'.src = e.src ∧ e'.dst = e.dst ∧ e'.gate.Holds W)
    (hw : GWalk W n es k a z) : GWalk W n es' k a z := by
  induction hw with
  | nil a => exact .nil a
  | cons e he hs hd hg _ ih =>
    obtain ⟨e', he', h1, h2, h3⟩ := h e he hg
    exact .cons e' he' (h1.trans hs) (h2.trans hd) h3 ih

theorem gwalk_resolve_iff {s : Prep.Gate → Option Bool} {W : World} {n k : ℕ} {es : List GEdge} {a z : Fin n}
    (hs : ∀ g, Settles (s g) (g.Holds W)) : GWalk W n (resolve s es) k a z ↔ GWalk W n es k a z := by
  constructor <;> refine gwalk_of_active fun e he hg => ?_
  · obtain ⟨e', he', h⟩ := List.mem_filterMap.1 he
    refine ⟨e', he', ?_⟩
    split at h <;> cases h
    · exact ⟨rfl, rfl, (hs _ _ ‹_›).2 rfl⟩
    · exact ⟨rfl, rfl, hg⟩
  · cases h : s e.gate with
    | none => exact ⟨e, List.mem_filterMap.2 ⟨e, he, by simp [h]⟩, rfl, rfl, hg⟩
    | some b =>
      obtain rfl : b = true := (hs _ _ h).1 hg
      exact ⟨⟨e.src, e.dst, .always⟩, List.mem_filterMap.2 ⟨e, he, by simp [h]⟩, rfl, rfl, trivial⟩

/-- Settling edges by the reference evaluator. -/
def exactOp : _root_.Ops.EdgeOp where
  id := "settle by the reference evaluator"
  run I _ _ _ _ es := resolve (settle I) es
  Premise I W := Admissible I W
  preserves I W hW n ℓ S T es := by
    have hs g : Settles (settle I g) (g.Holds W) := fun _ h =>
      (semanticAnswer_gate.1 (Reference.run_sound I _ _ _ (settle_run.1 h)).symm).2 W hW
    simp only [_root_.Ops.LinkQ, gwalk_resolve_iff hs]

end Cascade.Ops.ExactSettlement
