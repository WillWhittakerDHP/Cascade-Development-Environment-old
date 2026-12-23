import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Change against error under other plausibilities over runs

Friedman and Halpern give plausibility to sets of runs. Change is then the preferred explanation when the runs that
make every report true are together more plausible than those that make some report false. For finitely many runs and
totally ordered plausibilities, if a union is as plausible as the more plausible of its parts, as for a ranking or a
possibility measure, this compares single runs, and only their order matters (`plausibility_lt_iff`). For infinitely
many runs, or for plausibilities that are only partially ordered, single runs need not decide the comparison. For a
probability they do not (`shut_mostProbable_iff`, `open_moreProbable_iff`). Even when they do, the answer can differ
from that of the additive ranking with the same prices.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

theorem plausibility_lt_iff {E L : Type*} [Finite E] [LinearOrder L] {Pl : Set E → L}
    (hPl : ∀ A B, Pl (A ∪ B) = max (Pl A) (Pl B)) {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    Pl B < Pl A ↔ ∃ a ∈ A, ∀ b ∈ B, Pl {b} < Pl {a} := by
  have le {S : Set E} {x : E} (hx : x ∈ S) : Pl {x} ≤ Pl S := by
    rw [← Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 hx), hPl]; exact le_max_left _ _
  have att {S : Set E} (hS : S.Nonempty) : ∃ x ∈ S, Pl S = Pl {x} := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty => exact absurd hS Set.not_nonempty_empty
    | @insert a S _ _ ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨a, by simp, by simp⟩
      obtain ⟨x, hx, e⟩ := ih hS
      rw [Set.insert_eq, hPl, e]
      rcases max_choice (Pl {a}) (Pl {x}) with h | h
      exacts [⟨a, .inl rfl, h⟩, ⟨x, .inr hx, h⟩]
  obtain ⟨a, ha, ea⟩ := att hA
  obtain ⟨b, hb, eb⟩ := att hB
  exact ⟨fun h => ⟨a, ha, fun x hx => ((le hx).trans_lt h).trans_eq ea⟩,
    fun ⟨x, hx, H⟩ => (eb.trans_lt (H b hb)).trans_le (le hx)⟩

/-- For any implausibility `κ` of runs with well-ordered values. -/
theorem exists_least_violated_empty_iff {W J L : Type*} {n : ℕ} [Fintype J] [LinearOrder L] [WellFoundedLT L]
    (κ : Run W n → L) (r : J → Report W n) :
    (∃ h, violated r h = ∅ ∧ ∀ h', κ h ≤ κ h') ↔
      (∃ h, violated r h = ∅) ∧ ∀ h', violated r h' ≠ ∅ → ∃ h, violated r h = ∅ ∧ κ h ≤ κ h' := by
  constructor
  · rintro ⟨h, h0, H⟩; exact ⟨⟨h, h0⟩, fun h' _ => ⟨h, h0, H h'⟩⟩
  · rintro ⟨hne, H⟩
    obtain ⟨h, h0, hm⟩ := (InvImage.wf κ wellFounded_lt).has_min {h | violated r h = ∅} hne
    refine ⟨h, h0, fun h' => ?_⟩
    by_cases e : violated r h' = ∅
    · exact not_lt.1 (hm h' e)
    · obtain ⟨x, hx, hx'⟩ := H h' e
      exact (not_lt.1 (hm x hx)).trans hx'

/-- Two steps at which only a move to the next of three states is allowed, each at price `2`, and two reports at price
`3`: "`0` at first" and "`2` at last". Added prices make every best run reject a report; with the dearest single
price in place of the sum, the one best run changes twice and rejects none. -/
theorem greatest_price_ne_sum :
    let c : Law (Fin 3) 2 := fun _ a b => if a = b then 0 else if (b : ℕ) = a + 1 then 2 else ⊤
    let r : Bool → Report (Fin 3) 2 := fun b => if b then ⟨2, {2}, 3⟩ else ⟨0, {0}, 3⟩
    (∀ h ∈ best c r, violated r h ≠ ∅) ∧
      {h | ∀ h', (Finset.univ.sup fun i => c i (h i.castSucc) (h i.succ)) ⊔ (Finset.univ.sup fun j => pen (r j) h) ≤
        (Finset.univ.sup fun i => c i (h' i.castSucc) (h' i.succ)) ⊔ Finset.univ.sup fun j => pen (r j) h'} =
        {![0, 1, 2]} := by
  intro c r
  constructor
  · simp only [ne_eq, violated_eq_empty_iff, best, rank, stepCost, pen, c, r, Fintype.sum_bool, Fin.sum_univ_two,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.forall_bool, if_true, Bool.false_eq_true, if_false]
    decide
  · ext h
    have e (h : Run (Fin 3) 2) : (Finset.univ.sup fun j => pen (r j) h) =
        (if h 2 = 2 then 0 else 3) ⊔ if h 0 = 0 then 0 else 3 := by
      simp [pen, r]
    simp only [e, c, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert h; decide

end Cascade.RankedRuns
