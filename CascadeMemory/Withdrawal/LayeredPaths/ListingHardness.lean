import CascadeMemory.Withdrawal.LayeredPaths.LayeredProfiles
import CascadeMemory.Choice.Transversal.SupplyEnumeration

/-!
# Listing minimal withdrawals is hard when transitions share reports

Take a formula in conjunctive normal form with three literals per clause, `c ≥ 1` clauses and `v` variables, no literal
lying in every clause, and let the literals be the reports. A layered path with `c + 1 + 2 * v` links, six values at
each layer and blocker sets of at most one report opens exactly when the withdrawal contains both literals of some
variable or meets every clause, and both its ends open separately (`clauseGates_separate`). The `v` pairs of opposite
literals are minimal withdrawals (`minimal_pair`), and there is another exactly when the formula is satisfiable
(`exists_other_minimal_iff`). An algorithm that lists the minimal withdrawals in time polynomial in the size of the
input and of the list, run for its bound at a list of `v` sets, would therefore decide satisfiability: unless P = NP
there is none for layered paths whose transitions may share reports, even with both ends opening separately, internal
layers of six values and blocker sets of one report.

When no report blocks two transitions such a listing is expected to exist (`listing_outputPolynomial_disjoint`; argued,
not proved here). Call a possible transition free when its blocker set is empty, and join two transitions that are not
free by an arc when the second starts at a value that free transitions reach from the end of the first, `lo` to those
whose start free transitions reach from `lo` and those whose end reaches `ro` freely to `ro`. The graph is acyclic, and
since the blocker sets are disjoint the minimal withdrawals are the unions of blocker sets along its chordless paths
from `lo` to `ro`, one for each path. Such paths are listed with polynomial delay by extending a prefix along a shortest
path once the vertices its earlier vertices point to are removed, and a shortest path has no chord. What is wanted is the
machine.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {c v : ℕ} (cl : Fin c → Fin 3 → Fin v × Bool)

/-- A withdrawal of literals holds both literals of some variable or meets every clause. -/
def PairOrMeets (W : Finset (Fin v × Bool)) : Prop :=
  (∃ i, (i, true) ∈ W ∧ (i, false) ∈ W) ∨ ∀ j, ∃ t, cl j t ∈ W

theorem minimal_pair (h : ∀ a, ∃ j, ∀ t, cl j t ≠ a) (i : Fin v) :
    Minimal (PairOrMeets cl) {(i, true), (i, false)} := by
  refine ⟨.inl ⟨i, by simp, by simp⟩, fun W hW hle => ?_⟩
  by_cases h2 : (i, true) ∈ W ∧ (i, false) ∈ W
  · simp [insert_subset_iff, h2]
  · rcases hW with ⟨i', h1, h1'⟩ | hW
    · obtain rfl : i' = i := by simpa using hle h1
      exact absurd ⟨h1, h1'⟩ h2
    · obtain ⟨a, ha⟩ : ∃ a, W ⊆ {a} := by
        rw [not_and_or] at h2
        rcases h2 with h2 | h2
        · exact ⟨_, fun x hx => by have := hle hx; simp only [mem_insert, mem_singleton] at this ⊢; aesop⟩
        · exact ⟨_, fun x hx => by have := hle hx; simp only [mem_insert, mem_singleton] at this ⊢; aesop⟩
      obtain ⟨j, hj⟩ := h a
      obtain ⟨t, ht⟩ := hW j
      exact absurd (mem_singleton.1 (ha ht)) (hj t)

theorem exists_other_minimal_iff (h : ∀ a, ∃ j, ∀ t, cl j t ≠ a) :
    (∃ W, Minimal (PairOrMeets cl) W ∧ ∀ i, W ≠ {(i, true), (i, false)}) ↔
      ∃ σ : Fin v → Bool, ∀ j, ∃ t, σ (cl j t).1 = (cl j t).2 := by
  classical
  constructor
  · rintro ⟨W, hW, hne⟩
    have np i : ¬ ((i, true) ∈ W ∧ (i, false) ∈ W) := fun hi =>
      hne i ((hW.2 (minimal_pair cl h i).1 (by simp [insert_subset_iff, hi])).antisymm (by simp [insert_subset_iff, hi]))
    refine ⟨fun i => decide ((i, true) ∈ W), fun j => ?_⟩
    obtain ⟨t, ht⟩ := (hW.1.resolve_left fun ⟨i, hi⟩ => np i hi) j
    refine ⟨t, ?_⟩
    rcases e : cl j t with ⟨i, b⟩
    rw [e] at ht
    cases b
    · simpa using fun h' => np i ⟨h', ht⟩
    · simpa using ht
  · rintro ⟨σ, hσ⟩
    obtain ⟨W, hle, hW⟩ := exists_minimal_le_of_wellFoundedLT (PairOrMeets cl) (univ.filter fun a => σ a.1 = a.2)
      (.inr fun j => (hσ j).imp fun t ht => by simpa using ht)
    refine ⟨W, hW, fun i hi => ?_⟩
    have h1 := hle (hi ▸ mem_insert_self _ _ : (i, true) ∈ W)
    have h2 := hle (hi ▸ by simp : (i, false) ∈ W)
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact absurd (h1.symm.trans h2) (by simp)

/-- The values of the gadget: waiting before (`s`) and after (`f`), the middle of a pair, and the literal chosen in the
current clause. -/
inductive ClauseGate
  | s | m | f | lit (t : Fin 3)
  deriving DecidableEq, Fintype

/-- Link `j < c` enters a literal of clause `j`, link `c` leaves the last clause free, and links `c + 1 + 2 * i` and
`c + 2 + 2 * i` pass through the middle of pair `i` under the positive and the negative literal of variable `i`. -/
def clauseGates (l : Fin (c + 1 + 2 * v)) : ClauseGate → ClauseGate → Option (Finset (Fin v × Bool))
  | .s, .s | .f, .f => some ∅
  | .s, .lit t => if h : (l : ℕ) = 0 ∧ 0 < c then some {cl ⟨0, h.2⟩ t} else none
  | .lit _, .lit t => if h : 0 < (l : ℕ) ∧ (l : ℕ) < c then some {cl ⟨l, h.2⟩ t} else none
  | .lit _, .f => if (l : ℕ) = c then some ∅ else none
  | .s, .m => if h : c < (l : ℕ) ∧ ((l : ℕ) - c) % 2 = 1 then some {(⟨((l : ℕ) - c - 1) / 2, by omega⟩, true)} else none
  | .m, .f => if h : c + 1 < (l : ℕ) ∧ ((l : ℕ) - c) % 2 = 0 then some {(⟨((l : ℕ) - c - 2) / 2, by omega⟩, false)}
      else none
  | _, _ => none

theorem clauseGates_avail_iff (hc : 0 < c) (W : Finset (Fin v × Bool)) :
    (ofTable (clauseGates cl) .s .f).Avail W ↔ PairOrMeets cl W := by
  constructor
  · rintro ⟨q, hq, h0, hn⟩
    have inv : ∀ L : Fin (c + 1 + 2 * v + 1), q L = .s ∨
        (∃ t, q L = .lit t ∧ 0 < (L : ℕ) ∧ (L : ℕ) ≤ c ∧ ∀ j : Fin c, (j : ℕ) < L → ∃ t, cl j t ∈ W) ∨
        (∃ i : Fin v, q L = .m ∧ (L : ℕ) = c + 2 + 2 * i ∧ (i, true) ∈ W) ∨ (q L = .f ∧ PairOrMeets cl W) := by
      intro L
      induction L using Fin.induction with
      | zero => exact .inl h0
      | succ j ih =>
        have hj := hq j
        rcases ih with h | ⟨t, h, h1, h2, h3⟩ | ⟨i, h, h1, h2⟩ | ⟨h, h1⟩ <;> rw [h] at hj <;>
          rcases hs : q j.succ with _ | _ | _ | t' <;> rw [hs] at hj <;> simp [clauseGates] at hj ⊢
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          exact ⟨_, by simp only; omega, singleton_subset_iff.1 hj⟩
        · obtain ⟨⟨rfl, hc'⟩, hj⟩ := hj
          rw [dif_pos ⟨rfl, hc'⟩] at hj
          refine ⟨hc', fun j1 hj1 => ⟨t', ?_⟩⟩
          obtain rfl : j1 = ⟨0, hc'⟩ := Fin.ext (by simpa using hj1)
          exact singleton_subset_iff.1 hj
        · exact .inr fun j1 => h3 j1 (by simp [hj.1])
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          refine ⟨hc'.2, fun j1 hj1 => ?_⟩
          rcases hj1.lt_or_eq with hj1 | hj1
          · exact h3 j1 (by simpa using hj1)
          · exact ⟨t', by rw [show j1 = ⟨j, hc'.2⟩ from Fin.ext hj1]; exact singleton_subset_iff.1 hj⟩
        · obtain ⟨hc', hj⟩ := hj
          rw [dif_pos hc'] at hj
          simp only [Fin.coe_castSucc] at h1
          refine .inl ⟨i, h2, ?_⟩
          rw [show i = ⟨((j : ℕ) - c - 2) / 2, by omega⟩ from Fin.ext (by simp only; omega)]
          exact singleton_subset_iff.1 hj
        · exact h1
    rcases inv (Fin.last _) with h | ⟨t, h, -⟩ | ⟨i, h, -⟩ | ⟨-, h⟩ <;> try rw [hn] at h
    · simp at h
    · simp at h
    · simp at h
    · exact h
  · rintro (⟨i, hi1, hi2⟩ | hW)
    · refine ⟨fun L => if (L : ℕ) ≤ c + 1 + 2 * i then .s else if (L : ℕ) = c + 2 + 2 * i then .m else .f,
        fun j => ?_, by simp, by have := i.isLt; simp only [Fin.val_last]; split_ifs <;> first | rfl | omega⟩
      simp only [Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> simp [clauseGates]
      all_goals first | omega | (refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [dif_pos ⟨by omega, by omega⟩, Option.getD_some,
        singleton_subset_iff])
      · convert hi1 using 2
        exact Fin.ext (by simp only; omega)
      · convert hi2 using 2
        exact Fin.ext (by simp only; omega)
    · choose τ hτ using hW
      refine ⟨fun L => if (L : ℕ) = 0 then .s else if h : (L : ℕ) ≤ c then .lit (τ ⟨L - 1, by omega⟩) else .f,
        fun j => ?_, by simp, by simp only [Fin.val_last]; split_ifs <;> first | rfl | omega⟩
      simp only [Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> simp [clauseGates]
      all_goals try first | contradiction | omega
      · obtain rfl : j = 0 := Fin.ext ‹(j : ℕ) = 0›
        simpa [hc] using hτ ⟨0, hc⟩
      · have h1 : 0 < j := Fin.pos_iff_ne_zero.2 fun h => ‹¬(j : ℕ) = 0› (by simp [h])
        have h2 : (j : ℕ) < c := by omega
        simpa [h1, h2] using hτ ⟨j, h2⟩
      · have : (j : ℕ) = c := by omega
        simp [this]

theorem clauseGates_separate (hc : 0 < c) :
    let S := ofTable (clauseGates cl) .s .f
    S.H1 ∧ S.H2 ∧ ¬ S.Avail ∅ ∧ S.InternalCardLe 6 ∧ (∀ i x y, (S.B i x y).card ≤ 1) ∧ S.Avail = PairOrMeets cl := by
  refine ⟨⟨fun _ => .s, fun _ => by simp [clauseGates], rfl⟩, ⟨fun _ => .f, fun _ => by simp [clauseGates], rfl⟩,
    fun h => ?_, fun _ _ _ => (by decide : Fintype.card ClauseGate ≤ 6), fun i x y => ?_,
    funext fun W => propext (clauseGates_avail_iff cl hc W)⟩
  · obtain ⟨_, h⟩ | h := (clauseGates_avail_iff cl hc ∅).1 h
    · simp at h
    · simpa using h ⟨0, hc⟩
  · cases x <;> cases y <;> simp only [clauseGates] <;> try split_ifs
    all_goals simp

/-- A layered path by its table: `k` values at each of the `n + 1` layers, the reports `Fin r`, for each transition
`none` when it is impossible and otherwise its blocker set, and the two ends. -/
structure PathTable where
  (n k r : ℕ)
  table : Fin n → Fin k → Fin k → Option (Finset (Fin r))
  lo : Fin k
  ro : Fin k

/-- The three sizes in unary, the ends one-hot, and the table entry by entry: `false` for an impossible transition,
otherwise `true` and the membership word of its blocker set. -/
def PathTable.bits (P : PathTable) : List Bool :=
  ([P.n, P.k, P.r].flatMap fun m => List.replicate m true ++ [false]) ++ List.ofFn (fun x => decide (x = P.lo)) ++
    List.ofFn (fun x => decide (x = P.ro)) ++
    (List.finRange P.n).flatMap fun i => (List.finRange P.k).flatMap fun x => (List.finRange P.k).flatMap fun y =>
      match P.table i x y with
      | none => [false]
      | some B => true :: Choice.Transversal.word B

/-- Some machine lists the minimal withdrawals of every layered path whose ends open separately and whose blocker sets
are pairwise disjoint (some may be empty), each once and each after a mark, in time polynomial in the length of the
table and of the list.  Every minimal withdrawal is the blocker set of a crossing (`Layered.minimal_eq_blk`), and when
reports may be shared no such machine exists unless P = NP (`exists_other_minimal_iff`). With disjoint blocker sets one
is expected: the minimal withdrawals correspond to the chordless paths of an acyclic graph on the transitions that are
not free, and those are listed with polynomial delay. -/
def listing_outputPolynomial_disjoint : Cascade.Wanted := ⟨∃ (M : Turing.TM2ComputableAux Bool Bool) (d : ℕ),
  ∀ P : PathTable, (ofTable P.table P.lo P.ro).H1 → (ofTable P.table P.lo P.ro).H2 →
    ¬ (ofTable P.table P.lo P.ro).Avail ∅ →
    (∀ i x y i' x' y', (i, x, y) ≠ (i', x', y') →
      Disjoint ((ofTable P.table P.lo P.ro).B i x y) ((ofTable P.table P.lo P.ro).B i' x' y')) →
    ∃ L : List (Finset (Fin P.r)), L.Nodup ∧ (∀ W, W ∈ L ↔ Minimal (ofTable P.table P.lo P.ro).Avail W) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm (P.bits.map M.inputAlphabet.invFun)
        (some ((L.flatMap fun W => true :: Choice.Transversal.word W).map M.outputAlphabet.invFun))
        ((P.bits.length + (L.flatMap fun W => true :: Choice.Transversal.word W).length + 2) ^ d))⟩

end Cascade.Withdrawal.LayeredPaths
