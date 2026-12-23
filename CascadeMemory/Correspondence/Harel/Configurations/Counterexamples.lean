import Cascade.Correspondence.Harel
import Cascade.Sufficiency
import Mathlib.Data.Fintype.Prod
import CascadeMemory.Correspondence.Harel.Configurations

open Cascade.Correspondence.Harel.Configurations (CSet Cfg Trans Trans.fire Y19 Y19_acyclic afterB cmem enc inState
  move obsC obsG opV viewA ΓA β ι)


/-!
# Limits of reading Harel configurations as conditions of one bearer

* **Occurrences as elements.**  Domain elements are *occurrences* `(situation, aspect)` of one bearer; `μ(x)` is the
  set of occurrences in which the bearer is in `x`.  This is a Harel model.  Its root meaning is the *free* product
  of the per-component marginals: it contains a pair whose configuration `(B, G)` no situation realizes
  (`occ_mixed_value`). The bearer's simultaneous conditions are the *diagonal* (same-situation) values
  (`occ_diagonal`).  Simultaneity is supplied by identifying the situation, not by Harel's model semantics.
* **Situations as elements.**  Putting situations themselves into `μ` is not a model at all: disjointness fails
  (`sit_not_disjoint`).  The obstruction is disjointness, not emptiness of `Y`.
* **Dependence on the tag model.**  `means_root_iff` uses the tag model's exactly-one-element `μ`: a legal model with
  `μ(G) = ∅` loses two configurations (`gap_loses_configs`), and one with two elements in `μ(B)` has nine root values
  for six configurations (`dup_more_values`).
* **A generic lift.**  A value step defined uniformly from transition data (`liftV`) commutes with the source step
  for *every* sibling transition with an atomic or absent guard (`liftV_commutes_guarded`, `liftV_commutes_free`),
  and agrees with `opV` on configurations (`liftV_β_eq_opV`).  It reads a guard only off the entries, so it is wrong
  at a non-atomic guard (`liftV_nonatomic_guard_wrong`); `opT` reads the guard through constituency and has no such
  limit (`opT_fire`).
* **Result and present.**  On the `A`-evidence family the after-`β` question coincides with the present question
  `in(G)` (`afterB_eq_inG_on_ΓA`); the two families of `same_present_different_results` differ in a present answer
  (`present_G_fields_differ`).
* **The step-start choice, with a hypothetical `δ : G → F`.**  With a concurrent `D`-move in the same step, reading
  the guard at step start and sequential reading give different configurations (`start_vs_sequential`); under the
  sequential reading `viewA` is sufficient (`viewA_sufficient_sequential`).  The source text states no transition
  `δ`.

If the status also includes whether the event `β` occurs, the result is not a function of the configuration:
`result_not_config_question` in `Configurations/Events.lean`.
-/

namespace Cascade.Correspondence.Harel.Configurations.Counterexamples

open Cascade Cascade.FinHigraph Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## Occurrence model: the bearer's situations as tagged occurrences -/

/-- Two situations of the one bearer. -/
def cond0 : Fin 2 → Cfg
  | 0 => (.B, .E)
  | 1 => (.C, .G)

/-- `μ(x)`: the occurrences `(w, aspect)` in which the bearer is in `x`; aspect `false` for the
`A`-component, `true` for the `D`-component. -/
def occ (x : Fin 8) : List (Fin 2 × Bool) :=
  (List.finRange 2).filterMap (fun w => if (cond0 w).1.blob = x then some (w, false) else none) ++
  (List.finRange 2).filterMap (fun w => if (cond0 w).2.blob = x then some (w, true) else none)

/-- A genuine Harel model (disjoint on distinct atomic blobs). -/
theorem occ_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ occ x, d ∉ occ y := by decide

theorem occ_root :
    ordMeaning Y19 occ 0 =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (0, true)],
       .tup [.atom (0, false), .atom (1, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

/-- **The free product.**  The root means a value made of the `A`-occurrence of situation 0
(in `B`) and the `D`-occurrence of situation 1 (in `G`): configuration `(B, G)`, which the bearer
is in at no situation. -/
theorem occ_mixed_value :
    OrdMeans Y19 occ 0 (.tup [.atom (0, false), .atom (1, true)]) ∧
      (∀ w, cond0 w ≠ (.B, .G)) := by
  refine ⟨(mem_ordMeaning Y19 occ Y19_acyclic 0 _).mp (by rw [occ_root]; decide), ?_⟩
  decide

/-- **The diagonal is the bearer's conditions.**  The root values whose two occurrences belong to
one situation are exactly one per situation.  Matching the situation indices is a supplied construction that suffices
to recover the joint conditions from the free product.  It is not shown to be the only one (a compatibility relation, a
shared witness or an interface may carry the same information), nor is it derived from the records. -/
theorem occ_diagonal :
    (ordMeaning Y19 occ 0).filter (fun v => match v with
      | .tup [.atom p, .atom q] => decide (p.1 = q.1)
      | _ => false) =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

/-! ## Situations themselves as domain elements -/

def sit (x : Fin 8) : List (Fin 2) :=
  (List.finRange 2).filter (fun w => (cond0 w).1.blob = x || (cond0 w).2.blob = x)

/-- Not a model: a situation lies in `μ` of two distinct atomic blobs. -/
theorem sit_not_disjoint : ∃ x y : Fin 8, Y19.sub x = [] ∧ Y19.sub y = [] ∧ x ≠ y ∧
    ∃ d ∈ sit x, d ∈ sit y := ⟨3, 5, rfl, rfl, by decide, 0, by decide, by decide⟩

/-! ## The root/configuration bijection depends on the tag model -/

def gap (x : Fin 8) : List (Fin 8) := if x = 7 then [] else [x]

theorem gap_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ gap x, d ∉ gap y := by decide

/-- A legal model with `μ(G) = ∅`: the root has four values, and `(C, G)` — the one case in which
`β` fires — has none. -/
theorem gap_loses_configs :
    (ordMeaning Y19 gap 0).length = 4 ∧ enc (.C, .G) ∉ ordMeaning Y19 gap 0 := by decide

def dup (x : Fin 8) : List (Fin 8 × Bool) := (x, false) :: (if x = 3 then [(3, true)] else [])

theorem dup_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ dup x, d ∉ dup y := by decide

theorem dup_more_values : (ordMeaning Y19 dup 0).length = 9 := by decide

/-! ## A step lifted uniformly from transition data -/

/-- Replace the source atom by the target atom in a label-ordered pair, if the source is an entry
and the (atomic) guard is an entry.  Defined from `t` alone. -/
def liftV (t : Trans) : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if (a == t.src || d == t.src) &&
          (match t.guard with | none => true | some g => a == g || d == g)
      then (.tup [.atom (if a = t.src then t.tgt else a), .atom (if d = t.src then t.tgt else d)],
        true)
      else (.tup [.atom a, .atom d], false)
  | v => (v, false)

/-- Sibling basic states of one component. -/
def sibling (s t : Fin 8) : Bool :=
  (decide (s.val ∈ [3, 4]) && decide (t.val ∈ [3, 4])) ||
  (decide (s.val ∈ [5, 6, 7]) && decide (t.val ∈ [5, 6, 7]))

def atomicGuard : Option (Fin 8) → Bool
  | none => true
  | some g => decide (3 ≤ g.val)

/-- The commutation statement for one transition and one configuration. -/
def Commutes (tr : Trans) (c : Cfg) : Prop :=
  ∃ c' : Cfg, (tr.fire (ι c)).1 = ι c' ∧ (liftV tr (enc c)).1 = enc c' ∧
    (liftV tr (enc c)).2 = (tr.fire (ι c)).2

instance (tr : Trans) (c : Cfg) : Decidable (Commutes tr c) := by
  unfold Commutes; infer_instance

set_option maxRecDepth 100000 in
theorem liftV_commutes_guarded : ∀ (s t g : Fin 8) (c : Cfg),
    Counterexamples.sibling s t = true → atomicGuard (some g) = true → Commutes ⟨s, t, some g⟩ c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem liftV_commutes_free : ∀ (s t : Fin 8) (c : Cfg),
    Counterexamples.sibling s t = true → Commutes ⟨s, t, none⟩ c := by
  decide +kernel

theorem liftV_β_eq_opV (c : Cfg) : liftV β (enc c) = opV (enc c) := by
  revert c; decide

/-- …but the uniform lift is guard-blind to non-atomic `in(x)`: `in(D)` holds in every
configuration, yet no entry of a root value is `D`. -/
theorem liftV_nonatomic_guard_wrong :
    (Trans.fire ⟨4, 3, some 2⟩ (ι (.C, .E))).2 = true ∧
      (liftV ⟨4, 3, some 2⟩ (enc (.C, .E))).2 = «false» := by decide

/-! ## On the `A`-evidence family the result question is a present question -/

theorem afterB_eq_inG_on_ΓA : ∀ c ∈ ΓA, afterB c = inState 7 c := by
  rintro ⟨a, d⟩ ⟨-, h⟩
  simp only [obsC] at h; subst h; revert d; decide

theorem results_field_eq_present_field : Answer.Field ΓA afterB = Answer.Field ΓA (inState 7) :=
  Field.congr afterB_eq_inG_on_ΓA

/-- The two families of `same_present_different_results` do *not* have the same present answers:
the present question `in(G)` is open on one and determined on the other. -/
theorem present_G_fields_differ :
    false ∈ Answer.Field ΓA (inState 7) ∧
      false ∉ Answer.Field (restrict ΓA obsG) (inState 7) := by
  refine ⟨⟨(.C, .E), ⟨trivial, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  simp only [obsG] at hd; subst hd; revert h; cases a <;> decide

/-! ## The step-start choice, with a hypothetical concurrent `δ : G → F` -/

/-- Hypothetical: the source text states no such transition of Fig. 19. -/
def δ : Trans := ⟨7, 6, none⟩

/-- Both transitions, enabledness read at step start (Harel–Naamad). -/
def stepStart (S : CSet) : CSet :=
  let S1 := if β.enabled S then move S β.src β.tgt else S
  if δ.enabled S then move S1 δ.src δ.tgt else S1

/-- `δ` first, then `β` reading the intermediate configuration. -/
def stepSeq (S : CSet) : CSet := (β.fire (δ.fire S).1).1

theorem start_vs_sequential :
    stepStart (ι (.C, .G)) = ι (.B, .F) ∧ stepSeq (ι (.C, .G)) = ι (.C, .F) := by decide

/-- Under the sequential reading, "in `B` after the step?" factors through `A`'s mode alone. -/
theorem viewA_sufficient_sequential :
    ∀ c : Cfg, cmem 3 (stepSeq (ι c)) = (viewA c == .B) := by decide

/-- Under the step-start reading it does not. -/
theorem viewA_insufficient_start :
    viewA (.C, .G) = viewA (.C, .E) ∧
      cmem 3 (stepStart (ι (.C, .G))) ≠ cmem 3 (stepStart (ι (.C, .E))) := by decide

end Cascade.Correspondence.Harel.Configurations.Counterexamples
