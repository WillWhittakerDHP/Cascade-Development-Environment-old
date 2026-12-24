import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Agreement.Rejoining.Reconstruction

/-!
# Gluing factors into a carrier condition and a free-realization condition

The windows and `Glue` are those of `Form.Glue.Windows.JoinDependency`; extraction and reconstruction are those of
`Agreement.Rejoining.Reconstruction`.

1. `canon` is the reconstruction `Reconstruction.R` for the descriptions `res (U i)`, and
   `Field · (res (U i))` is the extraction `Reconstruction.E`.  Hence some `G` realizes `e` in `S` iff `canon S U e`
   does (`exists_realized_iff_canon`), and `field_subset_iff_subset_canon` is a Galois connection.
2. For a cover, `JD S U ↔ hullX S U ⊆ S` (`jd_iff_hull_subset`).  If `e` is locally attainable from `S` and
   `hullX S U ⊆ S`, realization in `univ` gives realization of `e` in `S` by `canon S U e`
   (`realized_canon_of_realized_univ`, for any windows).  For a cover by a nonempty family of windows,
   `Glue S U ↔ JD S U ∧ FreeRealization S U` (`glue_iff_jd_and_free`).  A running-intersection ordering gives free
   realization (`free_of_running`).  On the triangle the full product satisfies the join dependency without free
   realization, and the diagonal has both (`Examples.Triangle.univ_jd_not_free`, `Examples.Triangle.diag_jd_and_free`).
3. `Examples.Uncountable`: on an uncountable `Q` with windows all finite subsets and values `ℕ`, the family
   "injective on the window" is locally attainable and pairwise compatible but has no realization in
   the full product, so the full product (which satisfies JD) does not glue.  On a countable `Q` gluing at these
   windows is the join dependency (`Form.Glue.Windows.Cofinality.glue_iff_jd_of_cofinal`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Factorization

open Cascade.Answer Form.Glue.Windows.JoinDependency

variable {P ι : Type} {V : P → Type}

/-! ## 1. The canonical candidate is the reconstruction -/

theorem field_eq_E (U : ι → Set P) (G : Set (∀ p, V p)) :
    (fun i => Field G (res (U i))) = Reconstruction.E (fun i => res (V := V) (U i)) G := rfl

theorem canon_eq_R (S : Set (∀ p, V p)) (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) :
    canon S U e = Reconstruction.R S (fun i => res (U i)) e := rfl

theorem exists_realized_iff_canon (S : Set (∀ p, V p)) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∃ G, Realized S U e G) ↔ Realized S U e (canon S U e) :=
  Reconstruction.realize_iff e

theorem field_subset_iff_subset_canon {S G : Set (∀ p, V p)} (hG : G ⊆ S) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∀ i, Field G (res (U i)) ⊆ e i) ↔ G ⊆ canon S U e :=
  Reconstruction.gc hG e

/-! ## 2. Factorization: carrier condition and free realization -/

/-- The hull of `S` at the windows: all conditions every window reading of which is admissible. -/
def hullX (S : Set (∀ p, V p)) (U : ι → Set P) : Set (∀ p, V p) :=
  canon Set.univ U (fun i => Field S (res (U i)))

/-- Free realization: every locally attainable, pairwise compatible family is realized in the
full product.  The carrier `S` enters only through its window fields `Field S (res (U i))`. -/
def FreeRealization (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ e : ∀ i, Set (∀ p : U i, V p), LocallyAttainable S U e → PairwiseCompatible U e →
    ∃ G, Realized Set.univ U e G

variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

lemma subset_hullX : S ⊆ hullX S U := fun s hs => ⟨trivial, fun _ => ⟨s, hs, rfl⟩⟩

theorem jd_iff_hull_subset (hcov : ∀ p, ∃ i, p ∈ U i) : JD S U ↔ hullX S U ⊆ S := by
  rw [jd_iff_rectangle hcov]
  constructor
  · intro h g hg; exact h g hg.2
  · intro h g hg; exact h ⟨trivial, hg⟩

lemma locallyAttainable_univ (hA : LocallyAttainable S U e) : LocallyAttainable Set.univ U e :=
  fun i _ hx => let ⟨s, _, h⟩ := hA i hx; ⟨s, trivial, h⟩

theorem canon_univ_eq (hA : LocallyAttainable S U e) (hH : hullX S U ⊆ S) :
    canon Set.univ U e = canon S U e :=
  Set.ext fun _ => ⟨fun hg => ⟨hH ⟨trivial, fun i => hA i (hg.2 i)⟩, hg.2⟩,
    fun hg => ⟨trivial, hg.2⟩⟩

theorem realized_canon_of_realized_univ (hA : LocallyAttainable S U e) (hH : hullX S U ⊆ S)
    {G : Set (∀ p, V p)} (h : Realized Set.univ U e G) : Realized S U e (canon S U e) := by
  have h' := (exists_realized_iff_canon _ _ _).mp ⟨G, h⟩
  rw [canon_univ_eq hA hH] at h'
  exact ⟨fun _ hs => hs.1, h'.2⟩

theorem realized_univ_of_realized {G : Set (∀ p, V p)} (h : Realized S U e G) :
    Realized Set.univ U e G :=
  ⟨Set.subset_univ _, h.2⟩

theorem glue_iff_jd_and_free [Nonempty ι] (hcov : ∀ p, ∃ i, p ∈ U i) :
    Glue S U ↔ JD S U ∧ FreeRealization S U := by
  constructor
  · intro h
    exact ⟨jd_of_glue h, fun e hA hc =>
      let ⟨G, hG⟩ := h e hA hc; ⟨G, realized_univ_of_realized hG⟩⟩
  · rintro ⟨hJ, hF⟩ e hA hc
    obtain ⟨G, hG⟩ := hF e hA hc
    exact ⟨_, realized_canon_of_realized_univ hA ((jd_iff_hull_subset hcov).mp hJ) hG⟩

theorem free_of_running {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) : FreeRealization S U :=
  fun e hA hc => ⟨_, realized_canon_univ hRI e (locallyAttainable_univ hA) hc⟩

/-- `Cascade.Form.Glue.Windows.JoinDependency.glue_of_jd` for covers, from the factorization and `free_of_running`. -/
example {n : ℕ} [NeZero n] {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hcov : ∀ p, ∃ i, p ∈ U i) (hRI : RunningIntersection U) (hJ : JD S U) : Glue S U :=
  (glue_iff_jd_and_free hcov).mpr ⟨hJ, free_of_running hRI⟩

end Cascade.Agreement.Rejoining.Factorization
namespace Cascade.Agreement.Rejoining.Examples.Triangle
open Cascade.Answer Cascade.Form.Glue.Windows.JoinDependency
variable {P ι : Type} {V : P → Type}
variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

open Examples.NoRunningIntersection

lemma cover : ∀ p : Fin 3, ∃ i, p ∈ Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U i := by
  intro p
  fin_cases p
  · exact ⟨1, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩
  · exact ⟨0, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩
  · exact ⟨0, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩

theorem univ_jd_not_free :
    JD (V := B) Set.univ Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U ∧
      ¬ Factorization.FreeRealization (V := B) Set.univ
        Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U := by
  obtain ⟨hJ, hG⟩ := full_jd_not_glue
  exact ⟨hJ, fun hF => hG ((Factorization.glue_iff_jd_and_free cover).mpr ⟨hJ, hF⟩)⟩

theorem diag_jd_and_free :
    JD (V := B) diag Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U ∧
      Factorization.FreeRealization (V := B) diag Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U :=
  (Factorization.glue_iff_jd_and_free cover).mp diag_glue.1

end Cascade.Agreement.Rejoining.Examples.Triangle
namespace Cascade.Agreement.Rejoining.Factorization
open Cascade.Answer Cascade.Form.Glue.Windows.JoinDependency
variable {P ι : Type} {V : P → Type}
variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

/-! ## 3. All finite windows of a type -/

/-- Windows indexed by finite subsets: `W F = ↑F`. -/
def W {Q : Type} (F : Finset Q) : Set Q := ↑F

lemma W_cover {Q : Type} [DecidableEq Q] : ∀ p : Q, ∃ F : Finset Q, p ∈ W F :=
  fun p => ⟨{p}, by simp [W]⟩

instance {Q : Type} (F : Finset Q) : Finite (W F) := (Finset.finite_toSet F).to_subtype

end Cascade.Agreement.Rejoining.Factorization
namespace Cascade.Agreement.Rejoining.Examples.Uncountable
open Cascade.Answer Cascade.Form.Glue.Windows.JoinDependency
variable {P ι : Type} {V : P → Type}
variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

variable {Q : Type}

/-- On each window: injective `ℕ`-labellings. -/
def inj (F : Finset Q) : Set (Factorization.W F → ℕ) := {x | Function.Injective x}

lemma exists_inj_ext {A B : Set Q} (h : A ⊆ B) [Finite A] [Countable B] (z : A → ℕ)
    (hz : Function.Injective z) :
    ∃ x : B → ℕ, Function.Injective x ∧ resSub (V := fun _ => ℕ) h x = z := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat B
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, z a ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range z).bddAbove
    exact ⟨N, fun a => hN ⟨a, rfl⟩⟩
  refine ⟨fun p => if hp : p.1 ∈ A then z ⟨p.1, hp⟩ else N + 1 + c p, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p.1 ∈ A
    · by_cases hq : q.1 ∈ A
      · simp only [dif_pos hp, dif_pos hq] at hpq
        exact Subtype.ext (Subtype.mk.inj (hz hpq))
      · simp only [dif_pos hp, dif_neg hq] at hpq
        have := hN ⟨p.1, hp⟩; omega
    · by_cases hq : q.1 ∈ A
      · simp only [dif_neg hp, dif_pos hq] at hpq
        have := hN ⟨q.1, hq⟩; omega
      · simp only [dif_neg hp, dif_neg hq] at hpq
        exact hc (by omega)
  · funext a
    simp [resSub, a.2]

lemma field_inj_resSub {A B : Set Q} (h : A ⊆ B) [Finite B] :
    Field {x : B → ℕ | Function.Injective x} (resSub (V := fun _ => ℕ) h) =
      {z | Function.Injective z} := by
  have : Finite A := Finite.Set.subset B h
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ a b hab
    exact Subtype.ext (Subtype.mk.inj
      (hx hab : (⟨a.1, h a.2⟩ : B) = ⟨b.1, h b.2⟩))
  · intro hz
    obtain ⟨x, hx, hxz⟩ := exists_inj_ext h z hz
    exact ⟨x, hx, hxz⟩

theorem attainable : LocallyAttainable (V := fun _ : Q => ℕ) Set.univ Factorization.W inj := by
  classical
  intro F x _
  exact ⟨fun p => if hp : p ∈ Factorization.W F then x ⟨p, hp⟩ else 0, trivial,
    funext fun a => by simp [res, a.2]⟩

theorem compatible : PairwiseCompatible (V := fun _ : Q => ℕ) Factorization.W inj := by
  intro F G
  exact (field_inj_resSub (B := Factorization.W F) _).trans (field_inj_resSub (B := Factorization.W G) _).symm

theorem not_realized (hQ : ¬ Countable Q) :
    ¬ ∃ G, Realized (V := fun _ : Q => ℕ) Set.univ Factorization.W inj G := by
  classical
  rintro ⟨G, -, hG⟩
  have hne : (inj (∅ : Finset Q)).Nonempty :=
    ⟨fun p => absurd p.2 (by simp [Factorization.W]), fun a => absurd a.2 (by simp [Factorization.W])⟩
  obtain ⟨x, hx⟩ := hne
  rw [← hG ∅] at hx
  obtain ⟨g, hg, -⟩ := hx
  have hinj : Function.Injective g := by
    intro p q hpq
    have hm : res (V := fun _ : Q => ℕ) (Factorization.W {p, q}) g ∈ inj {p, q} := by
      rw [← hG]; exact ⟨g, hg, rfl⟩
    have := hm (a₁ := ⟨p, by simp [Factorization.W]⟩) (a₂ := ⟨q, by simp [Factorization.W]⟩) hpq
    exact congrArg Subtype.val this
  exact hQ hinj.countable

theorem univ_jd_not_glue (hQ : ¬ Countable Q) :
    JD (V := fun _ : Q => ℕ) Set.univ Factorization.W ∧ ¬ Glue (V := fun _ : Q => ℕ) Set.univ Factorization.W ∧
      ¬ Factorization.FreeRealization (V := fun _ : Q => ℕ) Set.univ Factorization.W :=
  ⟨fun g _ => ⟨g, trivial, fun _ _ => rfl⟩,
    fun h => not_realized hQ (h inj attainable compatible),
    fun h => not_realized hQ (h inj attainable compatible)⟩

theorem real_univ_not_glue : ¬ Glue (V := fun _ : ℝ => ℕ) Set.univ Factorization.W :=
  (univ_jd_not_glue (Q := ℝ) (not_countable)).2.1

end Cascade.Agreement.Rejoining.Examples.Uncountable
