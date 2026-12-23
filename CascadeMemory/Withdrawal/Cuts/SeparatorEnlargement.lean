import CascadeMemory.Withdrawal.Cuts.CutExactness
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Which separators suffice

Conditions with given scopes are put on configurations `K → V` with at least two values, and each half of a cut keeps
the conditions whose scope avoids the other side.  Composition is exact for all such conditions, all readings of the
closed sides and all withdrawals iff the reading of the separator distinguishes every two configurations that differ on
the separator and no scope meets both sides (`forall_cutEq_iff`).  Adding a set of coordinates to the separator
restores exactness for all conditions iff it is a vertex cover of the graph of pairs that some scope joins across the
cut (`forall_cutEq_enlarge_iff`).  A whole scope need not be added, and the least number of coordinates is the vertex
cover number of this bipartite graph; for finitely many coordinates that is the size of a largest matching, by König's
theorem, which is not proved here.

For given conditions and readings fewer coordinates may do.  Which do is decided by `forall_cut_eq_iff`, and adding
more keeps exactness (`cutEq_enlarge_mono`), so finitely many added coordinates can be removed one at a time until none
can be spared.  What is left is minimal under inclusion but may have more coordinates than necessary: when the scopes
join one coordinate to each of several others across the cut, that one coordinate and the set of the others are both
minimal for exactness under all conditions.  How to find a smallest set for given conditions other than by search is
open.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.TwoNode

open Windows

variable {K V ι T U U' : Type}

/-- The joint field after withdrawing `D` is the composition over `σ` of the two halves, each keeping the conditions
whose scope avoids the other side. -/
def CutEq (side : K → Side) (scope : ι → Set K) (σ : (K → V) → T) (E : ι → Set (K → V)) (a : (K → V) → U)
    (b : (K → V) → U') (D : Set ι) : Prop :=
  (fun x => (a x, b x)) '' J Set.univ (fun _ x => x) E D =
    field σ σ a b (J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.R}))
      (J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.L}))

theorem cutEq_iff {side : K → Side} {scope : ι → Set K} {σ : (K → V) → T} {E : ι → Set (K → V)} {a : (K → V) → U}
    {b : (K → V) → U'} {D : Set ι} : CutEq side scope σ E a b D ↔
      ∀ x ∈ J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.R}),
        ∀ y ∈ J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.L}),
          σ x = σ y → ∃ w ∈ J Set.univ (fun _ x => x) E D, a w = a x ∧ b w = b y :=
  image_pair_eq_field_iff ⟨id, id, σ, σ, fun _ _ => rfl⟩ (J_mono _ _ _ Set.subset_union_left)
    (J_mono _ _ _ Set.subset_union_left) a b

theorem forall_cutEq_iff [Nontrivial V] (side : K → Side) (scope : ι → Set K) (σ : (K → V) → T)
    (hσ : ∀ x y, (∀ k, side k = Side.S → x k = y k) → σ x = σ y) :
    (∀ (E : ι → Set (K → V)), (∀ i x y, (∀ k ∈ scope i, x k = y k) → y ∈ E i → x ∈ E i) →
      ∀ (U U' : Type) (a : (K → V) → U) (b : (K → V) → U'),
        (∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y) →
        (∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y) → ∀ D, CutEq side scope σ E a b D) ↔
      (∀ x y, σ x = σ y → ∀ k, side k = Side.S → x k = y k) ∧
        ∀ i, ∀ l ∈ scope i, ∀ r ∈ scope i, side l = Side.L → side r ≠ Side.R := by
  classical
  constructor
  · refine fun h => ⟨fun x y e k hk => ?_, fun i l hl r hr hsl hsr => ?_⟩
    · obtain ⟨w, -, h₁, h₂⟩ := cutEq_iff.1 (h (fun _ => Set.univ) (fun _ _ _ _ _ => trivial) V V (· k) (· k)
        (fun _ _ h => h k (by simp [hk])) (fun _ _ h => h k (by simp [hk])) ∅) x ⟨trivial, fun _ _ => trivial⟩ y
        ⟨trivial, fun _ _ => trivial⟩ e
      exact h₁.symm.trans h₂
    · obtain ⟨p, q, hpq⟩ := exists_pair_ne V
      let E : ι → Set (K → V) := fun j => {x | j = i → x l = x r}
      have free (x : K → V) {D : Set ι} (hi : i ∈ D) : x ∈ J Set.univ (fun _ x => x) E D :=
        ⟨trivial, fun j hj e => absurd (e ▸ hi) hj⟩
      obtain ⟨w, hw, h₁, h₂⟩ := cutEq_iff.1 (h E
        (fun j x y h hy e => by subst e; rw [h l hl, h r hr]; exact hy rfl) V V (· l) (· r)
        (fun _ _ h => h l (by simp [hsl])) (fun _ _ h => h r (by simp [hsr])) ∅)
        (fun _ => p) (free _ (.inr ⟨r, hr, hsr⟩))
        (Function.update (fun _ => p) r q) (free _ (.inr ⟨l, hl, hsl⟩))
        (hσ _ _ fun k hk => by rw [Function.update_of_ne fun e => by simp [e, hsr] at hk])
      have hw : w l = w r := hw.2 i (Set.notMem_empty i) rfl
      exact hpq (by simpa using h₁.symm.trans (hw.trans h₂))
  · rintro ⟨hσ', hs⟩ E hE U U' a b ha hb D
    refine cut_eq_of_surviving side (glueClosed_univ side) (fun _ x => x) E {i | ∃ k ∈ scope i, side k = Side.R}
      {i | ∃ k ∈ scope i, side k = Side.L} D (fun i _ => ?_)
      (fun i _ hi x y h => hE i x y fun k hk => h k fun e => hi ⟨k, hk, e⟩)
      (fun i _ hi x y h => hE i x y fun k hk => h k fun e => hi ⟨k, hk, e⟩) σ hσ' a ha b hb
    by_contra! h
    obtain ⟨⟨r, hr, hsr⟩, l, hl, hsl⟩ := h
    exact hs i l hl r hr hsl hsr

open Classical in
/-- The cut whose separator has the coordinates in `Z` added. -/
noncomputable def enlarge (side : K → Side) (Z : Set K) : K → Side := fun k => if k ∈ Z then Side.S else side k

theorem enlarge_eq {side : K → Side} {Z : Set K} {k : K} {s : Side} (hs : s ≠ Side.S) :
    enlarge side Z k = s ↔ k ∉ Z ∧ side k = s := by
  by_cases h : k ∈ Z <;> simp [enlarge, h, hs.symm]

/-- The pairs of a left and a right coordinate that lie in one scope. -/
def crossing (side : K → Side) (scope : ι → Set K) : SimpleGraph K :=
  .fromRel fun l r => side l = Side.L ∧ side r = Side.R ∧ ∃ i, l ∈ scope i ∧ r ∈ scope i

theorem forall_cutEq_enlarge_iff [Nontrivial V] (side : K → Side) (scope : ι → Set K) (Z : Set K) :
    (∀ (E : ι → Set (K → V)), (∀ i x y, (∀ k ∈ scope i, x k = y k) → y ∈ E i → x ∈ E i) →
      ∀ (U U' : Type) (a : (K → V) → U) (b : (K → V) → U'),
        (∀ x y, (∀ k, enlarge side Z k ≠ Side.R → x k = y k) → a x = a y) →
        (∀ x y, (∀ k, enlarge side Z k ≠ Side.L → x k = y k) → b x = b y) →
          ∀ D, CutEq (enlarge side Z) scope (restrictSep (enlarge side Z)) E a b D) ↔
      (crossing side scope).IsVertexCover Z := by
  rw [forall_cutEq_iff _ _ _ fun x y => (restrictSep_eq_iff _ x y).2,
    and_iff_right fun x y => (restrictSep_eq_iff _ x y).1]
  simp only [ne_eq, enlarge_eq (s := .L) nofun, enlarge_eq (s := .R) nofun]
  constructor
  · rintro h l r ⟨-, ⟨hl, hr, i, hil, hir⟩ | ⟨hr, hl, i, hir, hil⟩⟩ <;> by_contra! hn
    · exact h i l hil r hir ⟨hn.1, hl⟩ ⟨hn.2, hr⟩
    · exact h i r hir l hil ⟨hn.2, hr⟩ ⟨hn.1, hl⟩
  · rintro h i l hil r hir ⟨hlZ, hl⟩ ⟨hrZ, hr⟩
    exact (h ⟨by rintro rfl; simp [hl] at hr, .inl ⟨hl, hr, i, hil, hir⟩⟩).elim hlZ hrZ

theorem cutEq_enlarge_mono {side : K → Side} {scope : ι → Set K} {Z Z' : Set K} (hZ : Z ⊆ Z') {E : ι → Set (K → V)}
    {a : (K → V) → U} {b : (K → V) → U'} {D : Set ι}
    (h : CutEq (enlarge side Z) scope (restrictSep (enlarge side Z)) E a b D) :
    CutEq (enlarge side Z') scope (restrictSep (enlarge side Z')) E a b D := by
  have sub {s : Side} (hs : s ≠ Side.S) :
      {i | ∃ k ∈ scope i, enlarge side Z' k = s} ⊆ {i | ∃ k ∈ scope i, enlarge side Z k = s} := by
    rintro i ⟨k, hk, e⟩
    rw [enlarge_eq hs] at e
    exact ⟨k, hk, (enlarge_eq hs).2 ⟨fun h => e.1 (hZ h), e.2⟩⟩
  refine cutEq_iff.2 fun x hx y hy e => cutEq_iff.1 h
    x (J_mono _ _ _ (Set.union_subset_union_right D (sub (s := .R) (by simp))) hx)
    y (J_mono _ _ _ (Set.union_subset_union_right D (sub (s := .L) (by simp))) hy) ?_
  rw [restrictSep_eq_iff] at e ⊢
  refine fun k hk => e k ?_
  by_cases h' : k ∈ Z' <;> simp_all [enlarge]
  exact hk fun h => h' (hZ h)

end Cascade.Withdrawal.Cuts.TwoNode
