import CascadeMemory.Histories.Edits.EditTargets
import CascadeMemory.Inquiry.Revision.Acts

/-!
# Withdrawal, objection, re-admission and correction: counterexamples

A withdrawal that removes everything resting on the withdrawn tokens takes unions to intersections
(`withdraw_union_active`), so no `rests` relation expresses alternative support (`no_rests_for_alternative_support`),
which alternative justifications do (`Justification.Examples.Alternatives.alternative_support`).

* An upheld objection leaves its target's copy in force (`upheld_objection_spares_copy`).
* Withdrawal followed by re-admission does not reinstate dependents (`readmit_does_not_restore_copy`), and admission
  and withdrawal do not commute on a token admitted twice (`admit_withdraw_not_commute`).
* A correction by `rebase` forgets unrelated evidence (`rebase_forgets_unrelated`), while a correction of one entry
  keeps it (`tokenwise_correction_keeps`).
* In the example `Correct`, where the reading 7 is corrected to 3, re-deriving the inference by
  `Histories.Edits.Correct.rule` gives the same family as withdrawing the premise and admitting the new one
  (`rederive_eq_withdraw_admit`).
* A revision of the law separates two inquiries that no withdrawal separates (`law_revision_separates`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Counterexamples
open Revision Cascade.Answer Cascade.Family
open Cascade.Histories.Edits.Correct (rule)
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_mono)

theorem withdraw_union_active {M Tok : Type} (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw (W ∪ W')).active = (I.withdraw W).active ∩ (I.withdraw W').active := by
  ext t
  simp only [Inquiry.withdraw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun s hs => h s (Or.inl hs)⟩, ⟨ha, fun s hs => h s (Or.inr hs)⟩⟩
  · rintro ⟨⟨ha, h1⟩, ⟨-, h2⟩⟩
    exact ⟨ha, fun s hs => hs.elim (h1 s) (h2 s)⟩

/-- An inquiry over three tokens with a given resting relation, all active. -/
def mk3 {M : Type} (base : Set M) (content : Fin 3 → M → Prop) (rests : Fin 3 → Fin 3 → Prop) :
    Inquiry M (Fin 3) := ⟨base, content, rests, Set.univ⟩

theorem no_rests_for_alternative_support {M : Type} (base : Set M) (content : Fin 3 → M → Prop) :
    ¬ ∃ rests : Fin 3 → Fin 3 → Prop,
      2 ∈ ((mk3 base content rests).withdraw {0}).active ∧
      2 ∈ ((mk3 base content rests).withdraw {1}).active ∧
      2 ∉ ((mk3 base content rests).withdraw {0, 1}).active := by
  rintro ⟨rests, h0, h1, h01⟩
  apply h01
  have e : ({0, 1} : Set (Fin 3)) = {0} ∪ {1} := by ext; simp [or_comm]
  rw [e, withdraw_union_active]
  exact ⟨h0, h1⟩

theorem upheld_objection_spares_copy :
    famObj Copy.copied (Function.update (fun _ => Status.none) 0 Status.upheld) true = {true} ∧
      (Copy.copied.withdraw {0}).fam = Set.univ := by
  refine ⟨?_, Copy.copy_vs_independent.2.2.2.2.2⟩
  ext m
  constructor
  · rintro ⟨-, h⟩
    refine h 1 ⟨trivial, ?_⟩
    show keeps true (Function.update (fun _ : Fin 2 => Status.none) 0 Status.upheld 1)
    rw [Function.update_of_ne (by decide)]
    trivial
  · rintro (rfl : m = true)
    exact ⟨trivial, fun _ _ => rfl⟩

theorem readmit_does_not_restore_copy :
    1 ∈ Copy.copied.active ∧
      1 ∉ ((Copy.copied.withdraw {0}).admit 0 (fun m => m = true)).active := by
  refine ⟨trivial, ?_⟩
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact h 0 rfl (Relation.ReflTransGen.single ⟨rfl, rfl⟩)

/-- A chain `2 → 1 → 0` of resting. -/
def chain : Inquiry Unit (Fin 3) :=
  ⟨Set.univ, fun _ _ => True, fun t s => (t = 2 ∧ s = 1) ∨ (t = 1 ∧ s = 0), Set.univ⟩

theorem admit_withdraw_not_commute :
    2 ∈ ((chain.admit 1 (fun _ => True)).withdraw {0}).active ∧
      2 ∉ ((chain.withdraw {0}).admit 1 (fun _ => True)).active := by
  constructor
  · refine ⟨Set.mem_insert_of_mem _ trivial, fun s hs hd => ?_⟩
    have hs0 : s = 0 := hs
    subst hs0
    have key : ∀ b, Relation.ReflTransGen (chain.admit 1 (fun _ => True)).rests 2 b → b ≠ 0 := by
      intro b hb
      induction hb with
      | refl => decide
      | tail _ hs _ =>
        rcases hs with ⟨⟨-, rfl⟩ | ⟨rfl, -⟩, hne⟩
        · decide
        · exact absurd rfl hne
    exact key 0 hd rfl
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h 0 rfl (show chain.Depends 2 0 from (Relation.ReflTransGen.single
        (show chain.rests 2 1 from Or.inl ⟨rfl, rfl⟩)).tail (show chain.rests 1 0 from Or.inr ⟨rfl, rfl⟩))

/-- The inquiry whose inference token is **re-derived** from its premise's current content, by the
inference rule `Histories.Edits.Correct.rule`. -/
def rederived (prem : ℕ → Prop) : Inquiry ℕ (Fin 2) :=
  ⟨Set.univ, fun t => if t = 0 then prem else rule prem, fun t s => t = 1 ∧ s = 0, Set.univ⟩

theorem rederived_original : (rederived (· = 7)).fam = {7} := by
  ext m
  constructor
  · rintro ⟨-, h⟩; simpa [rederived] using h 0 trivial
  · rintro (rfl : m = 7)
    refine ⟨trivial, fun t _ => ?_⟩
    fin_cases t
    · simp [rederived]
    · simp [rederived, rule]

theorem rederive_eq_withdraw_admit : (rederived (· = 3)).fam = Correct.withdrawnReadmitted := by
  rw [Correct.correction_not_withdraw_admit.2]
  ext m
  constructor
  · rintro ⟨-, h⟩; simpa [rederived] using h 0 trivial
  · rintro (rfl : m = 3)
    refine ⟨trivial, fun t _ => ?_⟩
    fin_cases t
    · simp [rederived]
    · simp only [rederived, rule]
      intro h
      exact absurd (h 3 (by simp)) (by norm_num)

section AsOfProbe
open AsOf

/-- Evidence about time `1`, then about time `0`, then a correction of the time-`0` report by `rebase`. -/
def log3 : List AsOf.Act :=
  [.admit (fun h => h.2 = false), .admit (fun h => h.1 = true), .rebase (fun h => h.1 = false)]

theorem rebase_forgets_unrelated :
    asOf AsOf.act AsOf.leak1 (fun _ => True) log3 2 = {false} ∧
      asOf AsOf.act AsOf.leak1 (fun _ => True) log3 3 = Set.univ := by
  constructor
  · simp only [asOf, log3, runOps, List.take, List.foldl, AsOf.act, AsOf.leak1]
    exact AsOf.field_pin _ _ _ (true, false) ⟨⟨trivial, rfl⟩, rfl⟩ rfl fun h hh => hh.1.2
  · ext b
    simp only [asOf, log3, runOps, List.take, List.foldl, AsOf.act, AsOf.leak1, AsOf.fam, Cascade.Answer.Field,
      Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(false, b), rfl, rfl⟩

/-- Token-wise correction: the inquiry keeps its entries and replaces one. -/
def famL (cs : List (AsOf.H → Prop)) : Set AsOf.H := AsOf.fam (fun h => ∀ c ∈ cs, c h)

def entries : List (AsOf.H → Prop) := [fun h => h.2 = false, fun h => h.1 = true]

theorem tokenwise_correction_keeps :
    Field (famL (entries.set 1 (fun h => h.1 = false))) Prod.snd = {false} ∧
      Field (famL (entries.set 1 (fun h => h.1 = false))) Prod.fst = {false} := by
  have mem : ∀ h : AsOf.H, (∀ c ∈ entries.set 1 (fun h => h.1 = false), c h) ↔ h.2 = false ∧ h.1 = «false» := by
    intro h; simp [entries]
  constructor
  · exact AsOf.field_pin _ _ _ (false, false) ((mem _).2 ⟨rfl, rfl⟩) rfl fun h hh => ((mem h).1 hh).1
  · exact AsOf.field_pin _ _ _ (false, false) ((mem _).2 ⟨rfl, rfl⟩) rfl fun h hh => ((mem h).1 hh).2

end AsOfProbe

/-- Revise the law: widen the base. -/
def reviseBase (K : Inquiry ℕ Unit) : Inquiry ℕ Unit := { K with base := Set.univ }

theorem law_revision_separates :
    Fut (fun K W => Inquiry.withdraw K W) Inquiry.fam Set.univ Redundant.I Redundant.J ∧
      (reviseBase Redundant.I).fam ≠ (reviseBase Redundant.J).fam := by
  refine ⟨Redundant.profile_forgets_content.2, fun h => ?_⟩
  have h8 : (8 : ℕ) ∈ (reviseBase Redundant.J).fam := ⟨trivial, fun _ _ => Or.inr (by norm_num)⟩
  rw [← h] at h8
  exact absurd (h8.2 () trivial) (show ¬ ((8 : ℕ) < 3) by norm_num)

end Cascade.Inquiry.Revision.Counterexamples
