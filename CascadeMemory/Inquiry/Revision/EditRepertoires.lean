import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# What must be retained, by conclusion and by repertoire of later edits

A conclusion is a function `A` of the set of entries that have been asserted and not themselves withdrawn.  Its values
are of any kind: a family, an answer field, a verdict at each fault bound and finding, a posterior.  Entries that rest
on a withdrawn one stay in the set, and `A` accounts for their loss: `A E` may be `Justification.fam J E`, or the
family of those entries of `E` all of whose supports are in `E`.  Among inquiries with the same set `E`, the least
record for later withdrawals and admissions of entries of `B` is `A` on the subsets of `E ∪ B` (`fut_edit_iff`), so
dependence among entries is kept as far as it changes these values.  For fault-bounded establishment the
entailment warrant, the producer map and the bound determine this record; the producer of an entry whose content is
vacuous is not determined by it (`established_congr_units`).

When the interpretation of the question may change too, and every operation and every interpretation is allowed, the
least record is the present interpretation with the least record for each interpretation (`fut_reinterpret_iff`).
One reachable state at each length does not make a finite record possible: all the states can differ in their later
answers (`no_finite_record_of_squares`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (runOps runOps_cons Fut le_fut)

section Edits
variable {Tok O : Type}

/-- Withdraw the entries `e.1` themselves, then add the entries `e.2`.  What rests on a withdrawn entry is not removed
from the set; its loss is part of the conclusion, which is kept as a function of the set.
An objection that is not met withdraws its target.  A correction withdraws one version of an entry and adds another,
versions being separate entries. -/
def edit (s : (Set Tok → O) × Set Tok) (e : Set Tok × Set Tok) : (Set Tok → O) × Set Tok :=
  (s.1, s.2 \ e.1 ∪ e.2)

/-- `B = ∅` is withdrawal alone, and `B = E` withdrawal and re-admission: both need `A` on the subsets of `E`. -/
theorem fut_edit_iff (A A' : Set Tok → O) (E B : Set Tok) :
    Fut edit (fun s => s.1 s.2) {e | e.2 ⊆ B} (A, E) (A', E) ↔ ∀ S ⊆ E ∪ B, A S = A' S := by
  constructor
  · intro h S hS
    have := h [(Sᶜ, S ∩ B)] (by simp)
    have e : E \ Sᶜ ∪ S ∩ B = S := by
      ext t; have := @hS t; simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_inter_iff] at *; tauto
    simpa only [runOps, List.foldl_cons, List.foldl_nil, edit, e] using this
  · intro h
    refine le_fut (fun s s' => s.2 = s'.2 ∧ s.2 ⊆ E ∪ B ∧ ∀ S ⊆ E ∪ B, s.1 S = s'.1 S) ?_ ?_
      ⟨rfl, Set.subset_union_left, h⟩
    · rintro ⟨a, D⟩ ⟨a', _⟩ ⟨rfl, hD, h⟩; exact h D hD
    · rintro ⟨a, D⟩ ⟨a', _⟩ e he ⟨rfl, hD, h⟩
      exact ⟨rfl, Set.union_subset (Set.diff_subset.trans hD) (he.trans Set.subset_union_right), h⟩

end Edits

open Support.Additivity in
theorem established_congr_units {G M U : Type*} (c : G → Set M) {u u' : G → U} (C : Set M)
    (h : ∀ g, c g ≠ Set.univ → u g = u' g) (k : ℕ) (T : Finset G) (cond : M → Finset U → Prop) :
    Established c u C k T cond ↔ Established c u' C k T cond := by
  have key (m : M) (F : Finset U) (g : G) : (u g ∉ F → m ∈ c g) ↔ (u' g ∉ F → m ∈ c g) := by
    by_cases hg : c g = Set.univ
    · simp [hg]
    · rw [h g hg]
  simp only [Established, Admitted, key]

section Reinterpretation
variable {S Op J O : Type}

/-- Operate on the state, or change the interpretation of the question. -/
def reinterpret (act : S → Op → S) (s : S × J) : Op ⊕ J → S × J
  | .inl o => (act s.1 o, s.2)
  | .inr j => (s.1, j)

/-- `q j s` is the answer in state `s` to the question as interpreted by `j`, reported with `j`. -/
theorem fut_reinterpret_iff (act : S → Op → S) (q : J → S → O) (s s' : S) (j j' : J) :
    Fut (reinterpret act) (fun x => (x.2, q x.2 x.1)) Set.univ (s, j) (s', j') ↔
      j = j' ∧ ∀ i, Fut act (q i) Set.univ s s' := by
  constructor
  · refine fun h => ⟨congrArg Prod.fst (h [] (by simp)), fun i w _ => ?_⟩
    have run (w : List Op) (s : S) : runOps (reinterpret act) (s, i) (w.map .inl) = (runOps act s w, i) := by
      induction w generalizing s with
      | nil => rfl
      | cons o w ih => exact ih _
    have := h (.inr i :: w.map .inl) (by simp)
    simp only [runOps_cons, reinterpret, run] at this
    exact congrArg Prod.snd this
  · rintro ⟨rfl, h⟩
    refine le_fut (fun x y => x.2 = y.2 ∧ ∀ i, Fut act (q i) Set.univ x.1 y.1) ?_ ?_ ⟨rfl, h⟩
    · rintro ⟨x, i⟩ ⟨y, _⟩ ⟨rfl, h⟩; exact Prod.ext rfl (h i [] (by simp))
    · rintro ⟨x, i⟩ ⟨y, _⟩ (o | i') - ⟨rfl, h⟩
      · exact ⟨rfl, fun i => fut_act (h i) trivial⟩
      · exact ⟨rfl, h⟩

end Reinterpretation

/-- Count steps from `0` and report whether the count is a square.  The state after a history is its length, so one
state is reachable at each length.  Distinct states differ in some later answer, so no summary with finitely many values
answers every later question. -/
theorem no_finite_record_of_squares :
    (∀ w : List Unit, runOps (fun n _ => n + 1) 0 w = w.length) ∧
      (∀ n m, Fut (fun n (_ : Unit) => n + 1) IsSquare Set.univ n m ↔ n = m) ∧
      ∀ (K : Type) [Finite K] (κ : ℕ → K), ¬ ∃ r : K → List Unit → Prop,
        ∀ n w, IsSquare (runOps (fun n _ => n + 1) n w) ↔ r (κ n) w := by
  have run (w : List Unit) (n : ℕ) : runOps (fun n _ => n + 1) n w = n + w.length := by
    induction w generalizing n with
    | nil => rfl
    | cons _ w ih => exact (ih _).trans (by simp; omega)
  have inj (n m : ℕ) (h : Fut (fun n (_ : Unit) => n + 1) IsSquare Set.univ n m) : n = m := by
    by_contra hne
    wlog hlt : n < m generalizing n m
    · exact this m n (fun w hw => (h w hw).symm) (Ne.symm hne) (by omega)
    have hle : n ≤ m * m := hlt.le.trans (Nat.le_mul_self m)
    have h := h (.replicate (m * m - n) ()) (by simp)
    simp only [run, List.length_replicate, Nat.add_sub_cancel' hle, eq_iff_iff] at h
    obtain ⟨a, ha⟩ := h.1 ⟨m, rfl⟩
    have h1 : m < a := by by_contra hc; have := Nat.mul_self_le_mul_self (not_lt.1 hc); omega
    have : m * m + 2 * m + 1 ≤ a * a := by nlinarith
    omega
  refine ⟨fun w => by simp [run], fun n m => ⟨inj n m, fun h _ _ => by rw [h]⟩, fun K _ κ => ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨n, m, hne, hκ⟩ := Finite.exists_ne_map_eq_of_infinite κ
  exact hne (inj n m fun w _ => propext ((hr n w).trans (hκ ▸ (hr m w).symm)))

end Cascade.Inquiry.Revision
