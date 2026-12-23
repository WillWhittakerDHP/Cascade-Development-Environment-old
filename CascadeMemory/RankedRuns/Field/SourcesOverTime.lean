import CascadeMemory.RankedRuns.Field.SourcePricing
import CascadeMemory.RankedRuns.Field.TwoReport
import CascadeMemory.RankedRuns.ChangeVersusError.Threshold

/-!
# Earlier and later reports priced by source, and how the ranked models agree

A source is charged once, by whichever of its reports is dropped first. For any number of reports of one earlier and
one later state, the present answer is that of two reports carrying the prices of the two sides, whatever sources the
sides share. For any number of times, and sources spanning them, `projCost_add_comp` at the set of falsified reports
gives the least cost of a present answer as the minimum, over sets `S` of reports, of the cheapest run with that
answer that falsifies exactly `S`, plus the price of `S`. Only the prices depend on the sources, so by `settled_iff`
changing the sources changes a settled answer exactly when it changes which answer alone attains the least, finite,
minimum. The rank of dated runs is the run rank of the drop-cost model with a price per report, and the two-report
cost is a rank. Pricing by source in general is in `SourcePricing`; the two conventions for a ranking that is `⊤`
everywhere are compared in `BestAnswers`.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field

open DropCost

variable {J : Type*} [DecidableEq J]

section Sources

variable {Src : Type*} [DecidableEq Src] (src : J → Src) (w : Src → ℕ∞)

theorem copyCost_insert (r : J) (S : Finset J) :
    copyCost src w (insert r S) = copyCost src w S + if src r ∈ S.image src then 0 else w (src r) := by
  split_ifs with h
  · rw [copyCost, Finset.image_insert, Finset.insert_eq_of_mem h, add_zero, copyCost]
  · rw [copyCost, Finset.image_insert, Finset.sum_insert h, add_comm, copyCost]

theorem copyCost_le_additive (S : Finset J) : copyCost src w S ≤ additive (w ∘ src) S := by
  induction S using Finset.induction_on with
  | empty => simp [copyCost]
  | insert r S hr ih =>
    rw [copyCost_insert, additive, Finset.sum_insert hr, add_comm]
    exact add_le_add (by split_ifs <;> simp) ih

end Sources

/-- Reports with `late j` say 'shut' of the later state, the others 'open' of the earlier one. With
`TwoReport.settled_shut_iff` and `TwoReport.settled_open_iff`: treating reports as copies only lowers the prices of the
two sides (`copyCost_le_additive`), and it reverses a settled present exactly when it reverses which is the smaller, the
later side's price or the minimum of `d` and the earlier side's. -/
theorem field_present_eq_twoReport [Fintype J] (d : ℕ∞) {Φ : Finset J → ℕ∞} (hΦ : Monotone Φ) (h0 : Φ ∅ = 0)
    (late : J → Bool) :
    field (dropCost (fun h : Bool × Bool => if h.1 = h.2 then 0 else d) Φ
        fun j h => if late j then h.2 = false else h.1 = true) (TwoReport.present ∘ Prod.fst) =
      field (TwoReport.cost d (Φ {j | late j = false}) (Φ {j | late j = true})) TwoReport.present := by
  rw [field_run_comp hΦ]
  refine field_eq_of_projCost_eq (funext fun b => ?_)
  have hr (x y : Bool) {S : Finset J} (hS : ∀ j, j ∈ S ↔ if late j then y = true else x = false) :
      runRank (fun h : Bool × Bool => if h.1 = h.2 then 0 else d) Φ
        (fun j h => if late j then h.2 = false else h.1 = true) (x, y) = (if x = y then 0 else d) + Φ S := by
    rw [runRank]; congr 2; ext j; rw [hS]; simp only [falsified, Finset.mem_filter]; split_ifs <;> simp
  have hc := hr true false (S := ∅) (by simp)
  have he := hr false false (S := {j | late j = false}) (by simp)
  have hl := hr true true (S := {j | late j = true}) (by simp)
  have hb := hr false true (S := Finset.univ) (by simp)
  simp only [h0, if_true, reduceCtorEq, if_false, add_zero, zero_add] at hc he hl hb
  cases b
  · rw [TwoReport.projCost_present_shut]
    refine le_antisymm (le_min ((projCost_le_of rfl).trans hc.le) ((projCost_le_of rfl).trans he.le)) (le_projCost ?_)
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [TwoReport.present]
  · rw [TwoReport.projCost_present_open]
    refine projCost_eq_of ⟨(true, true), rfl, hl⟩ ?_
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [TwoReport.present]
    exact (hΦ (Finset.subset_univ _)).trans le_add_self

section Models

variable {W : Type*} {n : ℕ}

omit [DecidableEq J] in
theorem rank_eq_runRank [Fintype J] (c : Law W n) (r : J → Report W n)
    [∀ j (h : Run W n), Decidable (h (r j).t ∈ (r j).φ)] :
    rank c r = runRank (stepCost c) (additive fun j => (r j).e) fun j h => h (r j).t ∈ (r j).φ := by
  funext h
  rw [← cost_violated, cost, runRank, errCost, additive]
  congr 2
  ext j; simp [mem_violated, falsified]

theorem twoReport_cost_eq_rank (d eψ eφ : ℕ∞) (h : Run Bool 1) :
    TwoReport.cost d eψ eφ (h 0, h 1) = rank (RankedRuns.TwoReport.law fun a b => if a = b then 0 else d)
      (RankedRuns.TwoReport.reports {true} {false} eψ eφ) h := by
  rw [RankedRuns.TwoReport.rank_eq]
  simp [TwoReport.cost]

end Models

end Cascade.RankedRuns.Field
