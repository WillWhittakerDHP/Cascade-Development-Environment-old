import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Withdrawal.Records.Grounds
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Records near the bound that are quick to compute

A record that answers which `h`-sets of the `d` sources are survived has at least `2 ^ d.choose h` states
(`record_card_ge`).  At `h = d / 2` a record with at most three times that many keeps a short input as it is and makes
the table of answers for a long one (`nearRecord`, `polytimeRecord_of_nearRecord`).  Two statements are not yet proved
here: Kleitman's theorem on how the number of antichains, the states of the minimal-set record, grows
(`antichain_bits`), and that some record computable in polynomial time comes within a constant factor of the bound
(`polytime_record_near_bound`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Filter Topology

/-- The bits of an input: `d` in unary, then for each ground a mark and its membership word.  Its length is
`(d + 1) * (l.length + 1)`. -/
def inputBits (x : Σ d, List (Finset (Fin d))) : List Bool :=
  List.replicate x.1 true ++ false :: x.2.flatMap fun A => true :: List.ofFn fun i => decide (i ∈ A)

/-- Some function computable in polynomial time gives, for grounds that survive every loss of fewer than `d / 2`
sources, a word that determines which sets of `d / 2` sources they survive, and gives at most `N d` words to them. -/
def PolytimeRecord (N : ℕ → ℕ) : Prop :=
  ∃ r : (Σ d, List (Finset (Fin d))) → List Bool, Nonempty (Turing.TM2ComputableInPolyTime inputBits id r) ∧ ∀ d,
    (∀ l l' : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset → ResilientBelow (d / 2) l'.toFinset →
      r ⟨d, l⟩ = r ⟨d, l'⟩ → ∀ S : Finset (Fin d), S.card = d / 2 → (survivesL l S ↔ survivesL l' S)) ∧
    {w | ∃ l : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset ∧ r ⟨d, l⟩ = w}.encard ≤ N d

/-- The minimal-set record takes about `d.choose (d / 2)` bits: the logarithm of the number of antichains of sets of `d`
sources, divided by that, tends to one.  This is Kleitman's theorem on the Dedekind numbers (1969); only a Lean proof is
missing.  The minimal sets are computable in polynomial time and answer every rank (`survives_minimals`).  Since
`d.choose h` is asymptotic to `d.choose (d / 2)` when `|h - d / 2| = o(√d)`, for all such `h` this record is within a
factor `1 + o(1)` of the least number of bits, `d.choose h` (argued, not proved here). -/
def antichain_bits : Wanted := ⟨Tendsto (fun d : ℕ =>
  Real.logb 2 (Nat.card {G : Finset (Finset (Fin d)) // IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))}) /
    d.choose (d / 2)) atTop (𝓝 1)⟩

/-- An input of at most `d.choose (d / 2)` bits as it stands, and for a longer one the table of which sets of `d / 2`
sources are survived, a set being read off the binary digits of its place.  The two are told apart by the first bit.
The table is made only for inputs longer than `d.choose (d / 2)`, which is at least `2 ^ d / (d + 1)`, so there it is
polynomial in the input. -/
def nearRecord (x : Σ d, List (Finset (Fin d))) : List Bool :=
  if (inputBits x).length ≤ x.1.choose (x.1 / 2) then true :: inputBits x
  else false :: List.ofFn fun i : Fin (2 ^ x.1) =>
    let S : Finset (Fin x.1) := {j | (i : ℕ).testBit j}
    decide (S.card = x.1 / 2 ∧ survivesL x.2 S)

theorem inputBits_injective (d : ℕ) : Function.Injective fun l : List (Finset (Fin d)) => inputBits ⟨d, l⟩ := by
  intro l l' h
  replace h := (List.cons.inj (List.append_cancel_left h)).2
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons A l ih =>
    obtain _ | ⟨B, l'⟩ := l'
    · simp at h
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [ih (l' := l') h2, show A = B from Finset.ext fun i => by simpa using congrFun (List.ofFn_injective h1) i]

theorem encard_short_words (c : ℕ) : {w : List Bool | w.length ≤ c}.encard ≤ (2 * 2 ^ c : ℕ) := by
  have e : {w : List Bool | w.length ≤ c} = ⋃ k ∈ Finset.range (c + 1), Set.range (List.ofFn (n := k) (α := Bool)) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨_, h, _, List.ofFn_get w⟩, by rintro ⟨k, h, f, rfl⟩; simpa⟩
  rw [e, ← Nat.pow_succ']
  refine (Finset.set_encard_biUnion_le _ _).trans ?_
  simp only [List.ofFn_injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  exact_mod_cast (Nat.geomSum_lt le_rfl fun _ => Finset.mem_range.1).le

theorem polytimeRecord_of_nearRecord (h : Nonempty (Turing.TM2ComputableInPolyTime inputBits id nearRecord)) :
    PolytimeRecord fun d => 3 * 2 ^ d.choose (d / 2) := by
  refine ⟨nearRecord, h, fun d => ⟨fun l l' _ _ e S hS => ?_, ?_⟩⟩
  · by_cases h1 : (inputBits ⟨d, l⟩).length ≤ d.choose (d / 2) <;>
      by_cases h2 : (inputBits ⟨d, l'⟩).length ≤ d.choose (d / 2) <;>
      simp only [nearRecord, h1, h2, if_true, if_false, List.cons.injEq, true_and, reduceCtorEq, false_and] at e
    · rw [inputBits_injective d e]
    · have := congrFun (List.ofFn_injective e) ⟨Nat.ofBits fun j => decide (j ∈ S), Nat.ofBits_lt_two_pow _⟩
      simpa [hS] using this
  · let table (W : Finset (Finset (Fin d))) : List Bool :=
      false :: List.ofFn fun i : Fin (2 ^ d) => decide (({j | (i : ℕ).testBit j} : Finset (Fin d)) ∈ W)
    have sub : {w | ∃ l : List (Finset (Fin d)), ResilientBelow (d / 2) l.toFinset ∧ nearRecord ⟨d, l⟩ = w} ⊆
        (true :: ·) '' {w | w.length ≤ d.choose (d / 2)} ∪
          table '' (Finset.powersetCard (d / 2) (Finset.univ : Finset (Fin d))).powerset := by
      rintro _ ⟨l, -, rfl⟩
      by_cases h1 : (inputBits ⟨d, l⟩).length ≤ d.choose (d / 2)
      · exact .inl ⟨_, h1, by simp [nearRecord, h1]⟩
      · refine .inr ⟨{S ∈ Finset.powersetCard (d / 2) (Finset.univ : Finset (Fin d)) | survivesL l S},
          Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
        simp [nearRecord, h1, table]
    refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
    refine (add_le_add ((Set.encard_image_le _ _).trans (encard_short_words _)) (Set.encard_image_le _ _)).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_powerset, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    norm_cast
    exact (by ring : 2 * _ + _ = 3 * _).le

/-- Some record computable in polynomial time has at most a constant times the least number of states.  `nearRecord` is
one, once a machine that computes it in polynomial time is given (`polytimeRecord_of_nearRecord`).  With exactly
the least number there is no such record unless P = NP (argued, not proved here).  Comparing states with the family of
the empty ground would decide whether some `d / 2` sources meet every ground (`same_state_iff`).  For a 3-SAT formula
with `n` variables and `m` clauses, take as grounds the edges of the usual vertex-cover graph, with `m` isolated
vertices added: `d = 2 * n + 4 * m`, no cover has fewer than `d / 2` vertices, and one has `d / 2` exactly when the
formula is satisfiable. -/
def polytime_record_near_bound : Wanted := ⟨∃ K, PolytimeRecord fun d => K * 2 ^ d.choose (d / 2)⟩

end Cascade.Withdrawal.Grounds
