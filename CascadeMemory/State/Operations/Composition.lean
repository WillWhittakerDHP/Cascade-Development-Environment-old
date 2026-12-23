import CascadeMemory.State.Operations.FormationQualificationSuccession

/-!
# Summaries that suffice for composition

* `whole_value_iff`: a value of the whole is possible iff some compatible pair of parts has it.
* `factors_iff_contexts_agree`: composition with every context factors through a summary iff cases with equal summaries
  compose alike in every context.  Only the supplied contexts are compared: two graphs that connect the same vertices
  can be separated by deleting an edge
  (`Dynamics.FutureEquivalence.EdgeDeletion.Examples.ChainTriangle.deletion_separates`).
* For two binary channels A and B composed with a third, C, the count of active channels suffices when C is free
  (`count_suffices_for_free_join`).  When C mirrors A the count does not suffice (`count_loses_compatibility`), A with
  the count does (`keeping_A_and_count_suffices`), and every sufficient summary is injective on the four cases
  (`adequate_mirror_summary_injective`).
-/

namespace Cascade.State.Operations.Composition

open Cascade.Observation

theorem whole_value_iff {X Y V : Type} (xs : Set X) (ys : Set Y) (K : X → Y → Prop)
    (combine : X → Y → V) (v : V) :
    v ∈ Cascade.Answer.Field (Cascade.Assembly.join xs ys K) (fun p => combine p.1 p.2) ↔
      ∃ x ∈ xs, ∃ y ∈ ys, K x y ∧ combine x y = v := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hk⟩, hv⟩
    exact ⟨x, hx, y, hy, hk, hv⟩
  · rintro ⟨x, hx, y, hy, hk, hv⟩
    exact ⟨(x, y), ⟨hx, hy, hk⟩, hv⟩

theorem factors_iff_contexts_agree {X S C V : Type} (cases : Set X) (summary : X → S)
    (compose : X → C → Option V) :
    (∃ run : S → C → Option V, ∀ x ∈ cases, ∀ c, run (summary x) c = compose x c) ↔
    (∀ x ∈ cases, ∀ y ∈ cases, summary x = summary y → ∀ c, compose x c = compose y c) := by
  constructor
  · rintro ⟨run, hr⟩ x hx y hy he c
    rw [← hr x hx c, ← hr y hy c, he]
  · intro agree
    have resolves : Resolves cases summary compose := by
      intro x hx y hy he
      exact funext (agree x hx y hy he)
    obtain ⟨run, hr⟩ := (resolves_iff_factor.mp resolves)
    exact ⟨run, fun x hx c => congrFun (hr x hx).symm c⟩

/-- Whether the channels A and B are active. -/
abbrev PairState := Bool × Bool

/-- The count of active channels when C is not coupled to A and B: every combination is admitted. -/
def freeJoin (x : PairState) (c : Bool) : Option Nat := some (pairCount x + c.toNat)

theorem count_suffices_for_free_join :
    ∃ run : Nat → Bool → Option Nat, ∀ x c, run (pairCount x) c = freeJoin x c :=
  ⟨fun n c => some (n + c.toNat), fun _ _ => rfl⟩

theorem free_join_agreement_iff (x y : PairState) :
    freeJoin x = freeJoin y ↔ pairCount x = pairCount y := by
  constructor
  · intro h
    simpa [freeJoin] using congrFun h false
  · intro h
    funext c
    simp [freeJoin, h]

/-- The combinations in which C mirrors A. -/
def admitted : Set (PairState × Bool) := Cascade.Assembly.join Set.univ Set.univ
  (fun x c => c = x.1)

/-- The count of active channels when C mirrors A, and `none` for a combination that is not admitted. -/
def mirrorJoin (x : PairState) (c : Bool) : Option Nat :=
  if c = x.1 then some (pairCount x + c.toNat) else none

theorem mirrorJoin_admitted (x : PairState) (c : Bool) :
    (mirrorJoin x c).isSome = true ↔ (x, c) ∈ admitted := by
  cases x with
  | mk a b => cases a <;> cases b <;> cases c <;> simp [mirrorJoin, admitted, Cascade.Assembly.join]

theorem count_loses_compatibility :
    ¬ ∃ run : Nat → Bool → Option Nat, ∀ x c, run (pairCount x) c = mirrorJoin x c := by
  rintro ⟨run, hr⟩
  have left := hr (true, false) true
  have right := hr (false, true) true
  change run 1 true = some 2 at left
  change run 1 true = none at right
  rw [left] at right
  contradiction

theorem two_possible_whole_counts :
    mirrorJoin (true, false) true = some 2 ∧ mirrorJoin (false, true) false = some 1 := by decide

theorem keeping_A_and_count_suffices :
    ∃ run : (Bool × Nat) → Bool → Option Nat,
      ∀ x c, run (x.1, pairCount x) c = mirrorJoin x c :=
  ⟨fun s c => if c = s.1 then some (s.2 + c.toNat) else none, fun _ _ => rfl⟩

theorem mirror_responses_injective : Function.Injective mirrorJoin := by
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  have off := congrFun h false
  have on := congrFun h true
  cases a <;> cases b <;> cases d <;> cases e <;> simp_all [mirrorJoin, pairCount, countOn]

theorem adequate_mirror_summary_injective {S : Type} (summary : PairState → S)
    (run : S → Bool → Option Nat) (h : ∀ x c, run (summary x) c = mirrorJoin x c) :
    Function.Injective summary := by
  intro x y same
  apply mirror_responses_injective
  funext c
  rw [← h x c, ← h y c, same]

end Cascade.State.Operations.Composition
