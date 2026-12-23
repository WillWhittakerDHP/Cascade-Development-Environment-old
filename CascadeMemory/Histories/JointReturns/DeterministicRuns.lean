import CascadeMemory.Histories.JointReturns.BlockReturns
import CascadeMemory.Inquiry.Revision.Redesignation

/-!
# Joint returns of deterministic runs

A run of a deterministic system (`DLTS`, in `Inquiry/Revision/Redesignation.lean`) is read here as a state sequence:
`present S u` for a part `S` with word `u`, `present T v` for `T` with `v`, with values in `Option`, since a step may
be undefined.  `JointReturns` and `CompReturns`, which ask that the state that returns be defined, then become returns
of state sequences (`jointReturns_iff`, `compReturns_iff`), and blocks decide whether some joint word has a joint return
(`exists_jointReturns_iff_blocks`).

These equivalences assume that each part executes its whole run (`(S.exec S.init u).isSome`), so that the state is
defined after every prefix.  For one joint word this is needed (`Examples.DeadComponent.jointReturns_iff_needs_full_run`
in `PartialRuns.lean`).  One shared occurrence gives a joint return without it (`jointReturns_of_one_shared`, there),
and `PartialRunBlocks.lean` has the block condition for runs that may stop.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.DeterministicRuns

open OrderedCuts BlockReturns
open UnavoidableCuts (PossibleReturn)
open Inquiry.Revision.Redesignation (CompReturns DLTS DLTS.exec JointReturns JointWord jointPresent present)
open JointReturns (proj)

variable {L σ τ : Type}

/-- A Boolean alphabet read as a predicate. -/
abbrev P (A : L → Bool) : L → Prop := fun l => A l = true

theorem proj_eq (A : L → Bool) (w : List L) :
    Inquiry.Revision.Redesignation.proj A w = Histories.JointReturns.proj (P A) w := by
  simp [Inquiry.Revision.Redesignation.proj, Histories.JointReturns.proj]

theorem realizes_iff (A B : L → Bool) (u v w : List L) :
    Realizes (P A) (P B) w u v ↔ JointWord A B u v w := by
  unfold Realizes JointWord
  rw [← proj_eq, ← proj_eq]
  tauto

theorem exec_append (S : DLTS σ L) :
    ∀ (s : σ) (x y : List L), S.exec s (x ++ y) = (S.exec s x).bind fun s' => S.exec s' y := by
  intro s x y
  induction x generalizing s with
  | nil => simp [DLTS.exec]
  | cons l x ih => simp [DLTS.exec, ih, Option.bind_assoc]

/-- If the whole run executes, every prefix present is defined. -/
theorem present_isSome (S : DLTS σ L) {u : List L} (hS : (S.exec S.init u).isSome) (a : ℕ) :
    (present S u a).isSome := by
  rw [← List.take_append_drop a u, exec_append] at hS
  unfold present
  cases h : S.exec S.init (u.take a) with
  | none => simp [h] at hS
  | some s => simp

/-- Pairing two optional presents (the shape of `jointPresent`). -/
def optPair (p : Option σ × Option τ) : Option (σ × τ) :=
  p.1.bind fun s => p.2.map fun t => (s, t)

theorem optPair_isSome {p : Option σ × Option τ} (h1 : p.1.isSome) (h2 : p.2.isSome) :
    (optPair p).isSome := by
  obtain ⟨_ | s, _ | t⟩ := p <;> simp_all [optPair]

theorem optPair_inj {p q : Option σ × Option τ} (h1 : p.1.isSome) (h2 : p.2.isSome)
    (h3 : q.1.isSome) (h4 : q.2.isSome) (h : optPair p = optPair q) : p = q := by
  obtain ⟨_ | s, _ | t⟩ := p <;> obtain ⟨_ | s', _ | t'⟩ := q <;> simp_all [optPair]

/-- Along a joint word, `jointPresent` is the pairing of the `jointState` read through the
state sequences `present S u`, `present T v`. -/
theorem jointPresent_eq (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v w : List L}
    (hw : JointWord A B u v w) (k : ℕ) :
    jointPresent A B S T (w.take k) =
      optPair (jointState (P A) (P B) (present S u) (present T v) w k) := by
  have hpA : Inquiry.Revision.Redesignation.proj A (w.take k) <+: u := by
    rw [← hw.1]; exact (List.take_prefix k w).filter _
  have hpB : Inquiry.Revision.Redesignation.proj B (w.take k) <+: v := by
    rw [← hw.2.1]; exact (List.take_prefix k w).filter _
  have eA := List.prefix_iff_eq_take.1 hpA
  have eB := List.prefix_iff_eq_take.1 hpB
  rw [proj_eq] at eA eB
  unfold jointPresent jointState optPair present
  rw [proj_eq, proj_eq, eA, eB]
  simp only [List.length_take]
  rw [min_eq_left (proj_eq A (w.take k) ▸ hpA).length_le,
    min_eq_left (proj_eq B (w.take k) ▸ hpB).length_le]

theorem jointState_isSome (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v : List L}
    (w : List L) (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome)
    (k : ℕ) :
    (jointState (P A) (P B) (present S u) (present T v) w k).1.isSome ∧
      (jointState (P A) (P B) (present S u) (present T v) w k).2.isSome :=
   ⟨present_isSome S hS _, present_isSome T hT _⟩

theorem jointReturns_iff (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v w : List L}
    (hw : JointWord A B u v w) (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    JointReturns A B S T w ↔ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
      jointState (P A) (P B) (present S u) (present T v) w k₁ =
        jointState (P A) (P B) (present S u) (present T v) w k₂ := by
  have hs := jointState_isSome A B S T w hS hT
  constructor
  · rintro ⟨i, j, hij, hj, -, heq⟩
    rw [jointPresent_eq A B S T hw, jointPresent_eq A B S T hw] at heq
    exact ⟨i, j, hij, hj, optPair_inj (hs i).1 (hs i).2 (hs j).1 (hs j).2 heq⟩
  · rintro ⟨i, j, hij, hj, heq⟩
    refine ⟨i, j, hij, hj, ?_, ?_⟩
    · rw [jointPresent_eq A B S T hw]; exact optPair_isSome (hs i).1 (hs i).2
    · rw [jointPresent_eq A B S T hw, jointPresent_eq A B S T hw, heq]

theorem compReturns_iff (S : DLTS σ L) {u : List L} (hS : (S.exec S.init u).isSome) :
    CompReturns S u ↔ ∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ u.length ∧ present S u a₁ = present S u a₂ := by
  constructor
  · rintro ⟨a₁, a₂, h, h2, -, e⟩; exact ⟨a₁, a₂, h, h2, e⟩
  · rintro ⟨a₁, a₂, h, h2, e⟩
    exact ⟨a₁, a₂, h, h2, present_isSome S hS a₁, e⟩

theorem exists_jointReturns_iff (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {u v : List L}
    (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      PossibleReturn (P A) (P B) u v (present S u) (present T v) := by
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, (realizes_iff A B u v w).2 hw, (jointReturns_iff A B S T hw hS hT).1 hr⟩
  · rintro ⟨w, hw, hr⟩
    have hw' := (realizes_iff A B u v w).1 hw
    exact ⟨w, hw', (jointReturns_iff A B S T hw' hS hT).2 hr⟩

theorem shared_eq_projB (A B : L → Bool) {u : List L} (hu : ∀ l ∈ u, A l = true) :
    proj (fun a => P A a ∧ P B a) u = Inquiry.Revision.Redesignation.proj B u := by
  rw [shared_eq_proj_right (P A) (P B) hu, proj_eq]

theorem shared_eq_projA (A B : L → Bool) {v : List L} (hv : ∀ l ∈ v, B l = true) :
    proj (fun a => P A a ∧ P B a) v = Inquiry.Revision.Redesignation.proj A v := by
  rw [shared_eq_proj_left (P A) (P B) hv, proj_eq]

theorem exists_jointReturns_iff_blocks (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : Inquiry.Revision.Redesignation.proj B u = Inquiry.Revision.Redesignation.proj A v)
    (hS : (S.exec S.init u).isSome) (hT : (T.exec T.init v).isSome) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      ReturnWithinBlock (P A) (P B) u (present S u) ∨
        ReturnWithinBlock (P A) (P B) v (present T v) ∨
        CrossReturn (P A) (P B) u v (present S u) (present T v) := by
  rw [exists_jointReturns_iff A B S T hS hT]
  exact joint_return_iff_blocks (P A) (P B) hu hv
    (by rw [shared_eq_projB A B hu, shared_eq_projA A B hv, hj]) _ _

namespace Examples.DesignatedReturn

open Inquiry.Revision.Redesignation (AS BShared Lab Sc Tc uS vT)

/-- The return that `shared_no_joint_return` in `Inquiry/Revision/Redesignation.lean` excludes by comparing cuts is
excluded here by blocks: of the two shared occurrences, `S`'s return straddles both and `T`'s only the first. -/
theorem shared_no_joint_return_by_blocks :
    (Inquiry.Revision.Redesignation.proj BShared uS).length = 2 ∧ CompReturns Sc uS ∧ CompReturns (Tc .s) (vT .s) ∧
    ¬ ∃ w, JointWord AS BShared uS (vT .s) w ∧ JointReturns AS BShared Sc (Tc .s) w := by
  refine ⟨by decide, ⟨0, 3, by decide, by decide, rfl, rfl⟩,
    ⟨0, 2, by decide, by decide, rfl, rfl⟩, ?_⟩
  rw [exists_jointReturns_iff_blocks AS BShared Sc (Tc .s) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rintro (⟨a₁, a₂, h, h2, e, eb⟩ | ⟨a₁, a₂, h, h2, e, eb⟩ |
      ⟨a₁, a₂, b₁, b₂, ha, ha2, hb, hb2, eA, eB, e₁, e₂⟩)
  · simp only [uS, List.length_cons, List.length_nil] at h2
    interval_cases a₂ <;> interval_cases a₁ <;> revert e eb <;> decide
  · simp only [vT, List.length_cons, List.length_nil] at h2
    interval_cases a₂ <;> interval_cases a₁ <;> revert e eb <;> decide
  · simp only [uS, vT, List.length_cons, List.length_nil] at ha2 hb2
    interval_cases a₂ <;> interval_cases a₁ <;> interval_cases b₂ <;> interval_cases b₁ <;>
      revert eA eB e₁ e₂ <;> decide

end Examples.DesignatedReturn

end Cascade.Histories.JointReturns.DeterministicRuns
