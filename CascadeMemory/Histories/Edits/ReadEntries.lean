import CascadeMemory.Histories.Edits.Limits.CorrectionReach

/-!
# Corrections on cyclic justifications and with rules that read other entries

What makes contents determined and bounds the reach of a correction is which entries the rules of computed entries
actually read, `reads d u`, and not the justification graph.  If no infinite chain of computed entries reads on
from entry to entry, there is exactly one consistent assignment (`existsUnique_consistent`), and changing what is stored
at `e` changes only entries that lead back to `e` by such reading (`unchanged_of_not_reads`).  So a rule may read an
entry it does not rest on, and with finitely many entries a cycle is harmless when it contains a stored entry.

The condition cannot be weakened if the rules are not known (`existsUnique_consistent_iff`): without it, if there are
contents at all, some rules that read only what `reads` allows leave the contents undetermined.  On such a cycle the
particular rules decide.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.CorrectionReach

variable {E C : Type}

/-- The rule of each computed entry reads only the entries that `reads` gives it. -/
def ReadsOnly (kind : E → Bool) (reads : E → E → Prop) (rule : E → (E → Option C) → Option C) : Prop :=
  ∀ d, kind d = true → ∀ κ κ' : E → Option C, (∀ u, reads d u → κ u = κ' u) → rule d κ = rule d κ'

/-- The setup whose links are the readings of computed entries. -/
private def readSetup (kind : E → Bool) (reads : E → E → Prop) : Setup Unit E :=
  ⟨Set.univ, fun d => {B | kind d = true ∧ B = {u | reads d u}}⟩

private theorem dep_readSetup (kind : E → Bool) (reads : E → E → Prop) :
    (readSetup kind reads).Dep = fun d u => kind d = true ∧ reads d u := by
  funext d u; simp [Setup.Dep, readSetup]

private theorem transfer {kind : E → Bool} {reads : E → E → Prop} {rule : E → (E → Option C) → Option C}
    (h : ReadsOnly kind reads rule) :
    Local (readSetup kind reads) (fun d κ => if kind d = true then rule d κ else none) ∧
      ∀ σ κ, Consistent kind (fun d κ => if kind d = true then rule d κ else none) σ κ ↔ Consistent kind rule σ κ := by
  refine ⟨fun d κ κ' hκ => ?_, fun σ κ => forall_congr' fun d => by
    by_cases hd : kind d = true <;> simp [hd]⟩
  dsimp only
  split_ifs with hd
  · exact h d hd κ κ' fun u hu => hκ u (by rw [dep_readSetup]; exact ⟨hd, hu⟩)
  · rfl

variable {kind : E → Bool} {reads : E → E → Prop} {rule : E → (E → Option C) → Option C}

theorem existsUnique_consistent (hwf : WellFounded (flip fun d u => kind d = true ∧ reads d u))
    (h : ReadsOnly kind reads rule) (σ : E → Option C) : ∃! κ, Consistent kind rule σ κ := by
  classical
  simpa only [(transfer h).2] using
    determined (readSetup kind reads) kind _ (by rwa [dep_readSetup]) (transfer h).1 σ

theorem unchanged_of_not_reads (hwf : WellFounded (flip fun d u => kind d = true ∧ reads d u))
    (h : ReadsOnly kind reads rule) {e : E} {σ σ' κ κ' : E → Option C} (hσ : ∀ d, d ≠ e → σ' d = σ d)
    (hκ : Consistent kind rule σ κ) (hκ' : Consistent kind rule σ' κ') {d : E}
    (hd : ¬ Relation.ReflTransGen (fun d u => kind d = true ∧ reads d u) d e) : κ' d = κ d := by
  classical
  refine consistent_outside_reach (readSetup kind reads) kind _ (by rwa [dep_readSetup]) (transfer h).1 e hσ
    (((transfer h).2 σ κ).2 hκ) (((transfer h).2 σ' κ').2 hκ') d fun hr => hd ?_
  have := reach_sub_down _ kind e hr
  rwa [Down, dep_readSetup] at this

theorem existsUnique_consistent_iff [Nonempty C] (kind : E → Bool) (reads : E → E → Prop) :
    (∀ rule : E → (E → Option C) → Option C, ReadsOnly kind reads rule → ∀ σ, ∃! κ, Consistent kind rule σ κ) ↔
      WellFounded (flip fun d u => kind d = true ∧ reads d u) := by
  classical
  refine ⟨fun h => ?_, fun hwf rule h => existsUnique_consistent hwf h⟩
  by_contra hwf
  set r := flip fun d u => kind d = true ∧ reads d u
  have hnext (d : E) (hd : ¬ Acc r d) : ∃ u, (kind d = true ∧ reads d u) ∧ ¬ Acc r u := by
    by_contra hn
    push Not at hn
    exact hd ⟨d, fun u hu => hn u hu⟩
  choose next hread hacc using hnext
  obtain ⟨x, hx⟩ : ∃ x, ¬ Acc r x := by
    by_contra hn
    push Not at hn
    exact hwf ⟨hn⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  -- each entry of an endless chain copies the next one
  let rule : E → (E → Option C) → Option C := fun d κ => if hd : ¬ Acc r d then κ (next d hd) else none
  have hrule : ReadsOnly kind reads rule := fun d _ κ κ' hκ => by
    by_cases hd : ¬ Acc r d
    · simpa [rule, hd] using hκ _ (hread d hd).2
    · simp [rule, not_not.1 hd]
  have hc (v : Option C) : Consistent kind rule (fun _ => none) fun d => if ¬ Acc r d then v else none := fun d => by
    by_cases hd : ¬ Acc r d
    · simp [rule, hd, (hread d hd).1, hacc d hd]
    · simp [rule, hd]
  have := congrFun ((h rule hrule _).unique (hc none) (hc (some c))) x
  simp [hx] at this

end Cascade.Histories.Edits.CorrectionReach

namespace Cascade.Histories.Edits.Limits.Examples.Hidden
open CorrectionReach

/-- `bound_fails` is not due to a cycle or to undetermined contents: no entry rests on another, and the contents are
unique whatever is stored.  Entry `1` changes with entry `0` because it reads it. -/
theorem existsUnique_consistent (σ : Fin 2 → Option ℕ) :
    WellFounded (flip S.Dep) ∧ ∃! κ, Consistent kind rule σ κ := by
  refine ⟨⟨fun a => ⟨a, fun y h => absurd h (not_dep _ _)⟩⟩, CorrectionReach.existsUnique_consistent
    (reads := fun d u => d = 1 ∧ u = 0) ?_ (fun d hd κ κ' h => ?_) σ⟩
  · exact Subrelation.wf (r := (· < · : Fin 2 → Fin 2 → Prop)) (fun {a b} ⟨_, hb, ha⟩ => by subst ha hb; decide)
      wellFounded_lt
  · by_cases h1 : d = 1 <;> simp [rule, h1, h 0]

end Cascade.Histories.Edits.Limits.Examples.Hidden
