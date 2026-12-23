import Cascade.DescriptionCount
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Count

/-!
# Threshold questions about the description count

For a unary formula, "at least `n` descriptions satisfy it" is a formula of the reference language on any given input
(`fsem_atLeast`), so a threshold question is a polar question.  Whatever the constraints and reports, the possible
counts lie in the interval read from the candidates alone, over an acyclic organization
(`PossibleCount.mem_Icc`): ignoring a coupling can add counts but loses none.
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount
open Cascade Cascade.Answer

theorem cntR_eq_count (p : ℕ → Bool) (n : ℕ) : cntR p n = Nat.count (p ·) n := by
  induction n with
  | zero => simp [cntR]
  | succ n ih => rw [cntR_succ, Nat.count_succ, ih]

theorem PossibleCount.mem_Icc {I : Input} {φ : Fml} {k : ℕ} (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true)
    (h : PossibleCount I φ k) : k ∈ Set.Icc (countLo I φ) (countHi I φ) := by
  obtain ⟨W, hW, rfl⟩ := h
  have e (x : ℕ) : fsem I W I.laws [x] φ ↔ uev I.org (W.ref x) φ = true :=
    (fsem_usem I W I.laws x [] φ hu).trans (uev_iff I.org hc _ φ hu).symm
  refine ⟨cntR_mono _ fun x _ hx => ?_, cntR_mono _ fun x _ hx => ?_⟩
  · simpa [e] using List.all_eq_true.1 hx _ (hW.dom x)
  · exact List.any_eq_true.2 ⟨_, hW.dom x, by simpa [e] using hx⟩

/-- "At least `n` descriptions satisfy `φ`": some `n` of the declared descriptions all do.  It names every description,
so it depends on their number, which is part of the input. -/
def atLeast (I : Input) (φ : Fml) (n : ℕ) : Fml :=
  (((List.range I.nDesc).sublistsLen n).map fun S => (S.map (inst · φ)).foldr .and .tt).foldr .or .ff

theorem fsem_atLeast (I : Input) {φ : Fml} (hu : uf φ = true) (n : ℕ) (W : World) :
    fsem I W I.laws [] (atLeast I φ n) ↔ n ≤ countOf I φ W := by
  classical
  have hor (l : List Fml) : fsem I W I.laws [] (l.foldr .or .ff) ↔ ∃ ψ ∈ l, fsem I W I.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem_or, ih]
  have hand (l : List Fml) : fsem I W I.laws [] (l.foldr .and .tt) ↔ ∀ ψ ∈ l, fsem I W I.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem_and, ih]
  simp only [atLeast, hor, List.mem_map, exists_exists_and_eq_and, hand, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.mem_sublistsLen, fsem_inst I W I.laws [] _ φ hu, ← fsem_usem I W I.laws _ [] φ hu, countOf, cntR]
  constructor
  · rintro ⟨S, ⟨hS, rfl⟩, h⟩
    simpa [List.filter_eq_self.2 fun d hd => decide_eq_true (h d hd)] using
      (hS.filter fun x => decide (fsem I W I.laws [x] φ)).length_le
  · intro h
    refine ⟨_, ⟨(List.take_sublist n _).trans List.filter_sublist, List.length_take_of_le h⟩, fun d hd => ?_⟩
    simpa using (List.mem_filter.1 (List.mem_of_mem_take hd)).2

end Cascade.DescriptionCount
