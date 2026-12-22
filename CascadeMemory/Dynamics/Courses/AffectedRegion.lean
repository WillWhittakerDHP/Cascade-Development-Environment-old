import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# How far a difference spreads, when the law is deterministic and when it leaves a choice

A state assigns a value to every coordinate; `D x y` says that the next value at `y` may read the present
value at `x`.  Coordinate `y` is **unaffected** by exchanging `c` for `c'` when they agree on all that `y`
reads.

* `differ_subset_spread`: under maps that read only along `D`, the differences after `n` stages lie in the
  set reached from the first differences by `n` steps of `D`, stage by stage.
* A law that admits several successors has no such bound by itself.  `Coherent D R` asks that for every
  successor of `c` **one** successor of `c'` agree with it at all unaffected coordinates at once;
  `coherent_iff_bounded` says this is exactly the one-stage bound, and `coherent_runs` carries it along runs.
* Agreement at each unaffected coordinate separately, or at each `k` of them, is weaker for every `k`
  (`Examples.Parity.not_coherent`), and so is agreement on all finite sets of them
  (`Examples.EventuallyFalse.not_coherent`).
* `coherent_of_finite`: agreement on all finite sets does suffice when there are finitely many values and the
  successors of each state form a closed set.
-/

namespace Cascade.Dynamics.Courses.AffectedRegion

section General
variable {S V : Type*}

/-- The coordinates that read nothing on which the two states differ. -/
def Unaffected (D : S → S → Prop) (c c' : S → V) : Set S := {y | ∀ x, D x y → c x = c' x}

/-- What a set of coordinates can affect in `n` stages, stage `k` reading along `D k`. -/
def spread (D : ℕ → S → S → Prop) (A : Set S) : ℕ → Set S
  | 0 => A
  | n + 1 => {y | ∃ x ∈ spread D A n, D n x y}

theorem mem_spread_of_not_unaffected {D : ℕ → S → S → Prop} {A : Set S} {n : ℕ} {c c' : S → V} {y : S}
    (h : {x | c x ≠ c' x} ⊆ spread D A n) (hy : y ∉ Unaffected (D n) c c') : y ∈ spread D A (n + 1) := by
  simp only [Unaffected, Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨x, hx, hne⟩ := hy
  exact ⟨x, h hne, hx⟩

/-- **Deterministic spread.**  If each map leaves unaffected coordinates equal, two runs differ after `n`
stages only where the first differences can have spread. -/
theorem differ_subset_spread (D : ℕ → S → S → Prop) (F : ℕ → (S → V) → S → V)
    (hF : ∀ n c c', ∀ y ∈ Unaffected (D n) c c', F n c y = F n c' y) (r r' : ℕ → S → V)
    (hr : ∀ n, r (n + 1) = F n (r n)) (hr' : ∀ n, r' (n + 1) = F n (r' n)) (n : ℕ) :
    {y | r n y ≠ r' n y} ⊆ spread D {y | r 0 y ≠ r' 0 y} n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro y hy
    refine mem_spread_of_not_unaffected ih fun h => hy ?_
    rw [hr, hr', hF n _ _ y h]

/-- **Coherent matching**: one successor of `c'` agrees with the given successor of `c` at every unaffected
coordinate. -/
def Coherent (D : S → S → Prop) (R : (S → V) → (S → V) → Prop) : Prop :=
  ∀ c c' d, R c d → ∃ d', R c' d' ∧ ∀ y ∈ Unaffected D c c', d' y = d y

/-- Matching on every set of at most `k` unaffected coordinates.  The successor may change with the set. -/
def MatchUpTo (D : S → S → Prop) (R : (S → V) → (S → V) → Prop) (k : ℕ) : Prop :=
  ∀ c c' d, R c d → ∀ L : Finset S, L.card ≤ k → ↑L ⊆ Unaffected D c c' →
    ∃ d', R c' d' ∧ ∀ y ∈ L, d' y = d y

variable {D : S → S → Prop} {R : (S → V) → (S → V) → Prop}

/-- **Coherent matching is the bound for one stage**: some successor differs only at coordinates that read a
difference. -/
theorem coherent_iff_bounded :
    Coherent D R ↔ ∀ c c' d, R c d → ∃ d', R c' d' ∧ ∀ y, d y ≠ d' y → ∃ x, c x ≠ c' x ∧ D x y := by
  refine forall₄_congr fun c c' d _ => exists_congr fun d' => and_congr_right fun _ =>
    forall_congr' fun y => ?_
  constructor
  · intro h hne
    by_contra hn
    exact hne (h fun x hx => by_contra fun e => hn ⟨x, e, hx⟩).symm
  · intro h hy
    by_contra hne
    obtain ⟨x, e, hx⟩ := h (Ne.symm hne)
    exact e (hy x hx)

theorem Coherent.matchUpTo (h : Coherent D R) (k : ℕ) : MatchUpTo D R k :=
  fun c c' d hd _ _ hL => let ⟨d', h1, h2⟩ := h c c' d hd; ⟨d', h1, fun y hy => h2 y (hL hy)⟩

/-- **Coherent matching carries the bound along runs.**  From any other start there is a run that differs
only where the first differences can have spread. -/
theorem coherent_runs (D : ℕ → S → S → Prop) (R : ℕ → (S → V) → (S → V) → Prop)
    (h : ∀ n, Coherent (D n) (R n)) (r : ℕ → S → V) (hr : ∀ n, R n (r n) (r (n + 1))) (c' : S → V) :
    ∃ r' : ℕ → S → V, r' 0 = c' ∧ (∀ n, R n (r' n) (r' (n + 1))) ∧
      ∀ n, {y | r n y ≠ r' n y} ⊆ spread D {y | r 0 y ≠ c' y} n := by
  choose g hg hgy using fun n c => h n (r n) c (r (n + 1)) (hr n)
  let r' : ℕ → S → V := fun n => Nat.rec c' (fun n c => g n c) n
  refine ⟨r', rfl, fun n => hg n (r' n), fun n => ?_⟩
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact fun y hy => mem_spread_of_not_unaffected ih fun hu => hy (hgy n (r' n) y hu).symm

/-- **Compactness.**  With finitely many values and a closed set of successors of every state, matching on
all finite sets of unaffected coordinates gives coherent matching.  Closed is meant for agreement at finitely
many coordinates: a state all of whose finite parts are those of successors is a successor. -/
theorem coherent_of_finite [Finite V]
    (hcl : ∀ c e, (∀ L : Finset S, ∃ d, R c d ∧ ∀ y ∈ L, d y = e y) → R c e)
    (h : ∀ k, MatchUpTo D R k) : Coherent D R := by
  classical
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  intro c c' d hd
  have hclosed : IsClosed {e | R c' e} := by
    refine isClosed_of_closure_subset fun e he => hcl c' e fun L => ?_
    have ho : IsOpen ((L : Set S).pi fun y => ({e y} : Set V)) :=
      isOpen_set_pi L.finite_toSet fun _ _ => isOpen_discrete _
    obtain ⟨g, hg, hR⟩ := mem_closure_iff.1 he _ ho fun _ _ => rfl
    exact ⟨g, hR, fun y hy => hg y hy⟩
  let t : {L : Finset S // ↑L ⊆ Unaffected D c c'} → Set (S → V) :=
    fun L => {e | R c' e} ∩ (L.1 : Set S).pi fun y => {d y}
  have hc : ∀ L, IsClosed (t L) := fun L =>
    hclosed.inter (isClosed_set_pi fun _ _ => isClosed_discrete _)
  have hdir : Directed (· ⊇ ·) t := by
    intro L M
    refine ⟨⟨L.1 ∪ M.1, by rw [Finset.coe_union]; exact Set.union_subset L.2 M.2⟩, ?_, ?_⟩
    · exact fun e he => ⟨he.1, fun y hy => he.2 y (Finset.mem_union_left _ hy)⟩
    · exact fun e he => ⟨he.1, fun y hy => he.2 y (Finset.mem_union_right _ hy)⟩
  have _ : Nonempty {L : Finset S // ↑L ⊆ Unaffected D c c'} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir
    (fun L => let ⟨g, h1, h2⟩ := h _ c c' d hd L.1 le_rfl L.2; ⟨g, h1, fun y hy => h2 y hy⟩)
    (fun L => (hc L).isCompact) hc
  rw [Set.mem_iInter] at he
  exact ⟨e, (he ⟨∅, by simp⟩).1, fun y hy =>
    (he ⟨{y}, by simpa using hy⟩).2 y (by simp)⟩

end General

namespace Examples

namespace Parity

/-- No coordinate reads anything.  The successors of a state have the parity of its first value. -/
def R (k : ℕ) (c d : Fin (k + 1) → ZMod 2) : Prop := ∑ i, d i = c 0

/-- One coordinate is always free to correct the parity, so any `k` of the `k + 1` can be matched. -/
theorem matchUpTo (k : ℕ) : MatchUpTo (fun _ _ => False) (R k) k := by
  intro c c' d _ L hL _
  obtain ⟨j, hj⟩ : ∃ j, j ∉ L := by
    by_contra h
    push Not at h
    have : L = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, Fintype.card_fin] at hL
    omega
  refine ⟨Function.update d j (c' 0 - ∑ i ∈ Finset.univ.erase j, d i), ?_, fun y hy => ?_⟩
  · rw [R, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
    ring
  · exact Function.update_of_ne (fun e : y = j => hj (e ▸ hy)) _ _

/-- **No bound on the number of coordinates matched together suffices.** -/
theorem not_coherent (k : ℕ) : ¬ Coherent (fun _ _ => False) (R k) := by
  intro h
  obtain ⟨d', h1, h2⟩ := h (fun _ => 0) (fun _ => 1) (fun _ => 0) (by simp [R])
  obtain rfl : d' = fun _ => 0 := funext fun y => h2 y fun _ h => h.elim
  simp [R] at h1

end Parity

namespace EventuallyFalse

/-- No coordinate reads anything.  Any state may follow one whose first value is `true`; after one whose
first value is `false`, only states that are `true` somewhere. -/
def R (c d : ℕ → Bool) : Prop := c 0 = false → ∃ n, d n = true

/-- Every finite set of coordinates can be matched. -/
theorem matchUpTo (k : ℕ) : MatchUpTo (fun _ _ => False) R k := by
  classical
  intro c c' d _ L _ _
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset L
  exact ⟨Function.update d n true, fun _ => ⟨n, by simp⟩,
    fun y hy => Function.update_of_ne (fun e : y = n => hn (e ▸ hy)) _ _⟩

/-- **Matching every finite set does not suffice without closed successor sets.** -/
theorem not_coherent : ¬ Coherent (fun _ _ => False) R := by
  intro h
  obtain ⟨d', h1, h2⟩ := h (fun _ => true) (fun _ => false) (fun _ => false) (by simp [R])
  obtain ⟨n, hn⟩ := h1 rfl
  exact Bool.noConfusion ((h2 n fun _ h => h.elim).symm.trans hn)

end EventuallyFalse

end Examples

end Cascade.Dynamics.Courses.AffectedRegion
