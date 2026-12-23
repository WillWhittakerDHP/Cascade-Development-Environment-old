import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# What must be retained, by conclusion and by repertoire of later edits

A conclusion drawn from the entries that stand is a function `A` of the set of standing entries.  Its values are
of any kind: a family, an answer field, a verdict at each fault bound and finding, a posterior.  Among inquiries with
the same entries `E` standing, the least record for later withdrawals and admissions of entries of `B` is `A` on the
subsets of `E ∪ B` (`fut_edit_iff`).  For fault-bounded establishment the entailment warrant, the producer map and the
bound determine this record; the producer of an entry whose content is vacuous is not determined by it
(`established_congr_units`).

When the interpretation of the question may change too, the least record is the present interpretation with the
least record for each interpretation (`fut_reinterpret_iff`).  One reachable state at each length does not make a
finite record possible (`no_finite_record_of_squares`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)

section Edits
variable {Tok O : Type}

/-- Withdraw the entries `e.1`, then admit the entries `e.2`; the way conclusions depend on standing entries is kept.
An objection that is not met withdraws its target.  A correction withdraws one version of an entry and admits another,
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
    simpa [runOps, edit, e] using this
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
    simp only [runOps, List.foldl_cons, reinterpret] at this run
    simpa [run] using this
  · rintro ⟨rfl, h⟩
    refine le_fut (fun x y => x.2 = y.2 ∧ ∀ i, Fut act (q i) Set.univ x.1 y.1) ?_ ?_ ⟨rfl, h⟩
    · rintro ⟨x, i⟩ ⟨y, _⟩ ⟨rfl, h⟩; exact Prod.ext rfl (fut_obs (h i))
    · rintro ⟨x, i⟩ ⟨y, _⟩ (o | i') - ⟨rfl, h⟩
      · exact ⟨rfl, fun i => fut_act (h i) trivial⟩
      · exact ⟨rfl, h⟩

end Reinterpretation

/-- Count steps from `0` and report whether the count is a square.  The state after a history is its length, so one
state is reachable at each length, and no summary with finitely many values answers every later question. -/
theorem no_finite_record_of_squares :
    (∀ w : List Unit, runOps (fun n _ => n + 1) 0 w = w.length) ∧
      ∀ (K : Type) [Finite K] (κ : ℕ → K), ¬ ∃ r : K → List Unit → Prop,
        ∀ n w, IsSquare (runOps (fun n _ => n + 1) n w) ↔ r (κ n) w := by
  have run (w : List Unit) (n : ℕ) : runOps (fun n _ => n + 1) n w = n + w.length := by
    induction w generalizing n with
    | nil => rfl
    | cons _ w ih => exact (ih _).trans (by simp; omega)
  refine ⟨fun w => by simp [run], fun K _ κ => ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨n, m, hne, hκ⟩ := Finite.exists_ne_map_eq_of_infinite κ
  wlog hlt : n < m generalizing n m
  · exact this m n hne.symm hκ.symm (by omega)
  have hle : n ≤ m * m := hlt.le.trans (Nat.le_mul_self m)
  have h := (hr n (.replicate (m * m - n) ())).trans (hκ ▸ (hr m _).symm)
  simp only [run, List.length_replicate, Nat.add_sub_cancel' hle] at h
  obtain ⟨a, ha⟩ := h.1 ⟨m, rfl⟩
  have h1 : m < a := by by_contra hc; have := Nat.mul_self_le_mul_self (not_lt.1 hc); omega
  have := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h1)
  simp only [Nat.succ_eq_add_one] at this
  nlinarith

end Cascade.Inquiry.Revision
