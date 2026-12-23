import CascadeMemory.Choice.Transversal.SupplyEnumeration
import CascadeMemory.Choice.Transversal.SufficientChoiceSize
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# Is settling hard when the rivals are monotone?

From explicit tables, settling within `n` readings is NP-complete (`DecisionComplexity`, by a reduction from set cover).
Two structured forms are asked for here, as polynomial-time reductions from set cover, which is known to be NP-complete.

* Rivals that are upper sets listed explicitly, with every comparison accessible (`upperSets_hard`).  The reduction is
  `CoverInstance.toUpper`, and `CoverInstance.covers_iff_toUpper_settles` proves it correct.  It writes at most
  `(u + 1)(s + 1)` sets of `s` bits, so it is polynomial; what is not formalized is only that a Turing machine computes
  it in polynomial time.  The problem lies in NP: a settling strategy pruned to the nodes some rival enters is a
  certificate of polynomial size (`exists_settles_encard_nodes_le`).
* A monotone Boolean function given by its minimal supports, read variable by variable (`monotoneDNF_hard`).  This is
  open.  It is argued, not proved here, that the problem is decidable in polynomial space and in polynomial time for
  each fixed number of readings; for general circuits it is reported PSPACE-hard and for truth tables NC¹-hard.

The reduction to upper sets places the sets of the cover at the comparisons just below the top.  The same
embedding at a middle layer fails, since the comparisons above it report disjunctions of its readings; above the layer
just below the top there is only the top comparison, which holds of every rival.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Choice.Transversal (word)

/-- `k` in unary. -/
def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Set cover: `s` sets of `u` points and a budget `b`. -/
structure CoverInstance where
  (u s b : ℕ)
  sets : Fin s → Finset (Fin u)

/-- At most `b` of the sets cover every point. -/
def CoverInstance.Covers (I : CoverInstance) : Prop :=
  ∃ B : Finset (Fin I.s), B.card ≤ I.b ∧ ∀ x, ∃ j ∈ B, x ∈ I.sets j

def CoverInstance.bits (I : CoverInstance) : List Bool :=
  unary I.u ++ unary I.s ++ unary I.b ++ (List.finRange I.s).flatMap fun j => word (I.sets j)

/-- Some function computable in polynomial time sends each set-cover instance to an instance of `P` that holds exactly
when the cover exists. -/
def CoverReduces {α : Type} (bits : α → List Bool) (P : α → Prop) : Prop :=
  ∃ f : CoverInstance → α, Nonempty (Turing.TM2ComputableInPolyTime CoverInstance.bits bits f) ∧
    ∀ I, I.Covers ↔ P (f I)

/-- `m` rivals, each an upper set of subsets of `Fin c` listed by its members; `accept j y` says that response `y` is
acceptable for rival `j`; `n` readings. -/
structure UpperInstance where
  (c m r n : ℕ)
  rivals : Fin m → List (Finset (Fin c))
  upper : ∀ j, IsUpperSet {K | K ∈ rivals j}
  accept : Fin m → Fin r → Bool

def UpperInstance.bits (T : UpperInstance) : List Bool :=
  unary T.c ++ unary T.m ++ unary T.r ++ unary T.n ++
    (List.finRange T.m).flatMap (fun j => unary (T.rivals j).length ++ (T.rivals j).flatMap word) ++
    (List.finRange T.m).flatMap fun j => List.ofFn (T.accept j)

/-- The rivals can be settled within `n` comparisons, any comparison `K` reading whether `K` is in the rival. -/
def UpperInstance.Settles (T : UpperInstance) : Prop :=
  Settleable (fun j y => T.accept j y = true) (fun (K : Finset (Fin T.c)) j => decide (K ∈ T.rivals j)) Set.univ T.n
    Set.univ

section
open Finset

/-- The upper sets of a set-cover instance, on its `s` sets: rival `0` lists only the top; rival `x + 1` lists the
top and `univ \ {i}` for each set `i` containing the point `x`.  Rival `0` accepts response `0` and the others response `1`, and
the readings are the budget.  The comparison `univ \ {i}` reads whether the point is in set `i`. -/
def CoverInstance.toUpper (I : CoverInstance) : UpperInstance where
  c := I.s
  m := I.u + 1
  r := 2
  n := I.b
  rivals := Fin.cons [univ] fun x =>
    univ :: ((List.finRange I.s).filter (fun i => x ∈ I.sets i)).map fun i => univ.erase i
  upper := by
    intro j
    refine Fin.cases ?_ (fun x => ?_) j
    · intro K L h hK; simp at hK ⊢; subst hK; exact Finset.univ_subset_iff.1 h
    · intro K L h hK
      simp only [Fin.cons_succ, List.mem_cons, List.mem_map, List.mem_filter, Set.mem_setOf_eq] at hK ⊢
      rcases hK with rfl | ⟨i, hi, rfl⟩
      · exact .inl (Finset.univ_subset_iff.1 h)
      · by_cases hL : i ∈ L
        · left; ext a; simp; by_cases ha : a = i
          · exact ha ▸ hL
          · exact h (by simp [ha])
        · right; refine ⟨i, hi, ?_⟩; ext a; constructor
          · intro ha; exact h ha
          · intro ha; simp; rintro rfl; exact hL ha
  accept := fun j y => decide ((j = 0) ↔ (y = 0))

private def reads (I : CoverInstance) (K : Finset (Fin I.s)) (j : Fin (I.u + 1)) : Bool :=
  let T := I.toUpper; let K' : Finset (Fin T.c) := K; decide (K' ∈ T.rivals j)
private def accepts (I : CoverInstance) (j : Fin (I.u + 1)) (y : Fin 2) : Prop := I.toUpper.accept j y = true
private theorem erase_ne (I : CoverInstance) (i : Fin I.s) : (univ.erase i : Finset (Fin I.s)) ≠ univ := fun h => by
  have := h ▸ mem_univ i; simp at this
private theorem reads_zero (I : CoverInstance) (K) : reads I K 0 = true ↔ K = univ := by
  refine (@decide_eq_true_iff _ (_)).trans ?_
  exact List.mem_singleton
private theorem reads_succ (I : CoverInstance) (K) (x : Fin I.u) :
    reads I K x.succ = true ↔ K = univ ∨ ∃ i, x ∈ I.sets i ∧ univ.erase i = K := by
  refine (@decide_eq_true_iff _ (_)).trans ?_
  change K ∈ univ :: ((List.finRange I.s).filter (fun i => x ∈ I.sets i)).map (fun i => univ.erase i) ↔ _
  simp
private theorem accepts_zero (I : CoverInstance) (y) : accepts I 0 y ↔ y = 0 := by simp [accepts, CoverInstance.toUpper]
private theorem accepts_succ (I : CoverInstance) (y) (x : Fin I.u) : accepts I x.succ y ↔ y ≠ 0 := by
  simp [accepts, CoverInstance.toUpper, Fin.succ_ne_zero]
private theorem erase_inj (I : CoverInstance) {a i : Fin I.s} (h : univ.erase a = univ.erase i) : a = i := by
  by_contra hn
  have : a ∈ univ.erase i := by simp [hn]
  rw [← h] at this; simp at this

private theorem exists_cover (I : CoverInstance) (n : ℕ) (Γ : Set (Fin (I.u + 1))) (h0 : 0 ∈ Γ)
    (h : Settleable (accepts I) (reads I) Set.univ n Γ) :
    ∃ B : Finset (Fin I.s), B.card ≤ n ∧ ∀ x : Fin I.u, x.succ ∈ Γ → ∃ j ∈ B, x ∈ I.sets j := by
  classical
  have stop : ∀ Γ : Set (Fin (I.u+1)), 0 ∈ Γ → (∃ y, ∀ x ∈ Γ, accepts I x y) → ∀ x : Fin I.u, x.succ ∉ Γ := by
    rintro Γ h0 ⟨y, hy⟩ x hx
    exact (accepts_succ ..).1 (hy _ hx) ((accepts_zero ..).1 (hy _ h0))
  induction n generalizing Γ with
  | zero => exact ⟨∅, by simp, fun x hx => (stop Γ h0 ((settleable_zero_iff ..).1 h) x hx).elim⟩
  | succ n ih =>
    rcases (settleable_succ_iff ..).1 h with h | ⟨K, -, h⟩
    · exact ⟨∅, by simp, fun x hx => (stop Γ h0 h x hx).elim⟩
    obtain ⟨B, hB, hc⟩ := ih _ (show (0 : Fin (I.u+1)) ∈ cell (reads I) Γ K (reads I K 0) from ⟨h0, rfl⟩)
      (h (reads I K 0))
    have agree : ∀ x : Fin I.u, (∀ i, x ∈ I.sets i → univ.erase i ≠ K) → reads I K x.succ = reads I K 0 := by
      intro x hx
      rw [Bool.eq_iff_iff, reads_zero, reads_succ]
      exact ⟨fun h => h.elim id fun ⟨i, a, b⟩ => (hx i a b).elim, .inl⟩
    by_cases hK : ∃ i, univ.erase i = K
    · obtain ⟨i, rfl⟩ := hK
      refine ⟨insert i B, (card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
      by_cases hi : x ∈ I.sets i
      · exact ⟨i, by simp, hi⟩
      · obtain ⟨j, hj, hx⟩ := hc x ⟨hx, agree x fun a ha e => hi (erase_inj I e ▸ ha)⟩
        exact ⟨j, by simp [hj], hx⟩
    · exact ⟨B, by omega, fun x hx => hc x ⟨hx, agree x fun i _ e => hK ⟨i, e⟩⟩⟩

private theorem settleable_of_cover (I : CoverInstance) (B : List (Fin I.s)) (Γ : Set (Fin (I.u+1)))
    (h : ∀ x : Fin I.u, x.succ ∈ Γ → ∃ j ∈ B, x ∈ I.sets j) :
    Settleable (accepts I) (reads I) Set.univ B.length Γ := by
  induction B generalizing Γ with
  | nil =>
    refine (settleable_zero_iff ..).2 ⟨0, fun j hj => ?_⟩
    induction j using Fin.cases with
    | zero => simp [accepts_zero]
    | succ x => obtain ⟨_, h, _⟩ := h x hj; simp at h
  | cons i B ih =>
    refine (settleable_succ_iff ..).2 (.inr ⟨univ.erase i, trivial, fun o => ?_⟩)
    cases o with
    | false =>
      refine ih _ fun x hx => ?_
      obtain ⟨j, hj, hxj⟩ := h x hx.1
      rcases List.mem_cons.1 hj with rfl | hj
      · have h1 := hx.2
        rw [(reads_succ I _ x).2 (.inr ⟨j, hxj, rfl⟩)] at h1; simp at h1
      · exact ⟨j, hj, hxj⟩
    | true =>
      refine settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
        ((settleable_zero_iff ..).2 ⟨1, fun j hj => ?_⟩)
      induction j using Fin.cases with
      | zero => exact (erase_ne I i ((reads_zero ..).1 hj.2)).elim
      | succ x => simp [accepts_succ]

theorem CoverInstance.covers_iff_toUpper_settles (I : CoverInstance) : I.Covers ↔ I.toUpper.Settles := by
  change _ ↔ Settleable (accepts I) (reads I) Set.univ I.b Set.univ
  constructor
  · rintro ⟨B, hB, h⟩
    exact settleable_mono _ _ subset_rfl (by simpa using hB) subset_rfl
      (settleable_of_cover I B.toList Set.univ fun x _ => by simpa using h x)
  · intro h
    obtain ⟨B, hB, hc⟩ := exists_cover I I.b Set.univ trivial h
    exact ⟨B, hB, fun x => hc x trivial⟩

end

/-- Settling explicitly listed upper sets with all comparisons accessible is NP-hard.  `CoverInstance.toUpper` is a
correct reduction (`CoverInstance.covers_iff_toUpper_settles`); that a Turing machine computes it in polynomial time is what
remains to be formalized. -/
def upperSets_hard : Wanted := ⟨CoverReduces UpperInstance.bits UpperInstance.Settles⟩

/-- A monotone Boolean function of `n` variables given by its terms, and a number `d` of readings. -/
structure MonotoneDNF where
  (n d : ℕ)
  terms : List (Finset (Fin n))

def MonotoneDNF.bits (φ : MonotoneDNF) : List Bool :=
  unary φ.n ++ unary φ.d ++ φ.terms.flatMap (fun T => true :: word T) ++ [false]

/-- Its value is settled within `d` readings of variables: its decision-tree depth, the settling depth (`depth`) of
its value, is at most `d`. -/
def MonotoneDNF.DepthWithin (φ : MonotoneDNF) : Prop :=
  Settleable (fun (x : Fin φ.n → Bool) (b : Bool) => (b = true ↔ ∃ T ∈ φ.terms, ∀ i ∈ T, x i = true))
    (fun i x => x i) Set.univ φ.d Set.univ

/-- Deciding whether a monotone DNF has decision-tree depth at most `d`, with `d` in unary, is NP-hard.  What the
complexity of this problem is remains open, and so it does when the monotone function is given by a monotone circuit:
the statement asks for hardness without conjecturing it, and no hardness result for either form is known here.  A
polynomial-time algorithm would be an answer too.  A monotone DNF is a monotone circuit of about the same
size, so hardness for DNF input gives hardness for circuits, not conversely. -/
def monotoneDNF_hard : Wanted := ⟨CoverReduces MonotoneDNF.bits MonotoneDNF.DepthWithin⟩

end Cascade.Settling.Obstructions
