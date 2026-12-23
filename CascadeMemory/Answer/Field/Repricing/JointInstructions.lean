import CascadeMemory.Answer.Field.Repricing.Overwrites

/-!
# Instructions that write several reports together

Each instruction writes a whole block of reports, by prices each report is allowed to take.  The blocks may overlap.  Two
price lists show the same field after every sequence of instructions exactly when their fields agree now and after every
single writing, by allowed prices, of a union of finitely many blocks.  With all prices allowed these are overlapping joint instructions; with price
0 alone, blocks withdrawn with their source; and with one report to a block and price 0, `withdrawals_iff`: the record is
the field as a function of the sets that contain what is already withdrawn.  With finitely many reports and explanations
it takes finitely many values, whatever the prices.  `pullBack` carries the comparison of costs back through a revision.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Overwrites
open Finset Function

variable {ι E α : Type*} [DecidableEq ι]

theorem joint_seq_iff (P : Repricing.Field ι E α) (B : Set (Finset ι)) (V : ι → Set ℕ∞) (w w' : ι → ℕ∞) :
    (∀ l : List (Finset ι × (ι → ℕ∞)), (∀ s ∈ l, s.1 ∈ B ∧ ∀ i, s.2 i ∈ V i) → P.F (run l w) = P.F (run l w')) ↔
      P.F w = P.F w' ∧ ∀ C : Finset (Finset ι), ↑C ⊆ B → ∀ v, (∀ i, v i ∈ V i) →
        P.F (Field.overwrite (C.sup id) v w) = P.F (Field.overwrite (C.sup id) v w') := by
  constructor
  · intro h
    refine ⟨h [] (by simp), fun C hC v hv => ?_⟩
    have (js : List (Finset ι)) (u : ι → ℕ∞) :
        run (js.map (·, v)) u = Field.overwrite (js.toFinset.sup id) v u := by
      induction js generalizing u with
      | nil => funext j; simp [run, Field.overwrite]
      | cons S js ih =>
        simp only [List.map_cons, run, ih, overwrite_overwrite, List.toFinset_cons, Finset.sup_insert, id]
        congr 1; funext j; simp [Field.overwrite]
    have := this C.toList
    rw [Finset.toList_toFinset] at this
    rw [← this, ← this]
    exact h _ fun s hs => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hs
      exact ⟨hC (Finset.mem_toList.1 hS), hv⟩
  · rintro ⟨h0, h⟩ l hl
    have : l = [] ∨ ∃ C : Finset (Finset ι), ↑C ⊆ B ∧ ∃ v, (∀ i, v i ∈ V i) ∧
        ∀ u, run l u = Field.overwrite (C.sup id) v u := by
      clear h h0
      induction l with
      | nil => exact .inl rfl
      | cons s l ih =>
        obtain ⟨hs, hl⟩ := List.forall_mem_cons.1 hl
        right
        rcases ih hl with rfl | ⟨C, hC, v, hv, hr⟩
        · exact ⟨{s.1}, by simpa using hs.1, s.2, hs.2, fun u => by simp [run]⟩
        · refine ⟨insert s.1 C, by simpa [Set.insert_subset_iff] using ⟨hs.1, hC⟩, Field.overwrite (C.sup id) v s.2,
            fun i => ?_, fun u => by simp [run, hr, overwrite_overwrite]⟩
          unfold Field.overwrite; split
          exacts [hv i, hs.2 i]
    rcases this with rfl | ⟨C, hC, v, hv, hr⟩
    exacts [h0, by rw [hr, hr]; exact h C hC v hv]

/-- Withdrawing one more report restricts the record `T ↦ P.F (overwrite T 0 w)` to the sets that contain it. -/
theorem withdraw_update (T : Finset ι) (j : ι) (w : ι → ℕ∞) :
    Field.overwrite T 0 (update w j 0) = Field.overwrite (insert j T) 0 w := by
  funext i; by_cases hi : i = j <;> simp [Field.overwrite, hi]

theorem withdrawals_iff (P : Repricing.Field ι E α) (Z : Finset ι) (w w' : ι → ℕ∞) :
    (∀ l : List ι, P.F (l.foldl (fun u j => update u j 0) (Field.overwrite Z 0 w)) =
        P.F (l.foldl (fun u j => update u j 0) (Field.overwrite Z 0 w'))) ↔
      ∀ T, Z ⊆ T → P.F (Field.overwrite T 0 w) = P.F (Field.overwrite T 0 w') := by
  have key (l : List ι) (Z : Finset ι) (u : ι → ℕ∞) :
      l.foldl (fun u j => update u j 0) (Field.overwrite Z 0 u) = Field.overwrite (Z ∪ l.toFinset) 0 u := by
    induction l generalizing Z with
    | nil => simp
    | cons j l ih =>
      have : update (Field.overwrite Z 0 u) j 0 = Field.overwrite (insert j Z) 0 u := by
        funext i; by_cases hi : i = j <;> simp [Field.overwrite, hi]
      rw [List.foldl_cons, this, ih, List.toFinset_cons, insert_union, union_insert]
  simp only [key]
  exact ⟨fun h T hT => by simpa [union_eq_right.2 hT] using h T.toList, fun h l => h _ subset_union_left⟩

theorem finite_withdrawal_records [Finite ι] [Finite E] (P : Repricing.Field ι E α) :
    (Set.range fun (w : ι → ℕ∞) (T : Finset ι) => P.F (Field.overwrite T 0 w)).Finite :=
  (Set.Finite.pi' fun _ : Finset ι => (Set.finite_range P.q).finite_subsets).subset <| by
    rintro _ ⟨w, rfl⟩ T x ⟨e, he, -⟩
    exact ⟨e, he⟩

/-- The field after the reports in `S` are written by the prices of `v`, as an account of the prices before: the new
prices join the fixed costs, and the written reports are no longer charged. -/
def pullBack (P : Repricing.Field ι E α) (S : Finset ι) (v : ι → ℕ∞) : Repricing.Field ι E α :=
  ⟨fun e => P.c e + ∑ i ∈ P.D e ∩ S, v i, fun e => P.D e \ S, P.q⟩

/-- So `e` has no cheaper competitor after the revision exactly when it has none in `pullBack P S v` before it. -/
theorem K_pullBack (P : Repricing.Field ι E α) (S : Finset ι) (v w : ι → ℕ∞) :
    (pullBack P S v).K w = P.K (Field.overwrite S v w) := by
  funext e
  simp only [Field.K, pullBack, add_assoc]
  rw [← Finset.sum_inter_add_sum_sdiff (P.D e) S]
  congr 2 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;> simp_all [Field.overwrite]

end Cascade.Answer.Field.Repricing.Overwrites
