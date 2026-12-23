import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Agreement.Rejoining.Factorization

/-!
# Free realization for compatible families with finite local sets

Setting: constituents `Q` (any type), value types `V p` (any), windows `U : ι → Set Q` forming a
directed family (`Directed (· ⊆ ·) U`) that covers `Q`.  Windows may be infinite; no countability.

* `exists_limit`: when every local set is finite, assignments whose readings on each window eventually lie, along an
  ultrafilter, in the local sets have a limit all of whose window readings lie in them.  The windows are arbitrary.
* `extend_of_finite`: if `e` is pairwise compatible and every local set `e i` is finite, every
  `z ∈ e K` is the window reading of a full assignment `g` all of whose window readings lie in `e`.
* `realized_canon_univ_of_finite`: such `e` is realized in the full product by `canon univ U e`.
* `free_of_finite_windows_values`: finite windows and finite value types make every local set
  finite, so `FreeRealization S U` holds for every directed cover by finite windows.  The family `W` of all
  finite windows is such a cover (`W_directed`, `W_cover`).
* Directedness cannot be dropped: `triangle_boundary`, on the three two-point windows of `Fin 3`.
* Finiteness of the local sets cannot be dropped:
  `Cascade.Agreement.Rejoining.Examples.Uncountable.univ_jd_not_glue`, with injective
  `ℕ`-labellings on finite windows of an uncountable type.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.FiniteLocalSets

open Cascade.Answer JoinDependency Agreement.Rejoining.Factorization Filter

variable {Q ι : Type} {V : Q → Type}

lemma exists_agree {U : ι → Set Q} {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e)
    (i k : ι) {y : ∀ p : U k, V p} (hy : y ∈ e k) :
    ∃ w ∈ e i, ∀ p (hi : p ∈ U i) (hk : p ∈ U k), w ⟨p, hi⟩ = y ⟨p, hk⟩ := by
  have hm : resSub (Set.inter_subset_right : U i ∩ U k ⊆ U k) y ∈
      Field (e i) (resSub (Set.inter_subset_left : U i ∩ U k ⊆ U i)) := by
    rw [hc i k]; exact ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hwy⟩ := hm
  exact ⟨w, hw, fun p hi hk => congrFun hwy ⟨p, hi, hk⟩⟩

theorem exists_limit {α : Type} {U : ι → Set Q} {e : ∀ i, Set (∀ p : U i, V p)} (l : Ultrafilter α)
    (hfin : ∀ i, (e i).Finite) (g : α → ∀ p, V p)
    (h : ∀ i, ∃ y : α → ∀ p : U i, V p, (∀ᶠ a in l, y a ∈ e i) ∧ ∀ p : U i, ∀ᶠ a in l, y a p = g a p) :
    ∃ w : ∀ p, V p, ∀ i, res (U i) w ∈ e i ∧ ∀ p : U i, ∀ᶠ a in l, g a p = w p := by
  classical
  have h' : ∀ i, ∃ y ∈ e i, ∀ p : U i, ∀ᶠ a in l, g a p = y p := fun i => by
    obtain ⟨y, hy, hyg⟩ := h i
    obtain ⟨x, hx, hxy⟩ := (Ultrafilter.finite_biUnion_mem_iff (s := fun x => {a | y a = x}) (hfin i)).1
      (by filter_upwards [hy] with a ha using Set.mem_biUnion ha rfl)
    refine ⟨x, hx, fun p => ?_⟩
    filter_upwards [hyg p, hxy] with a h h' using h.symm.trans (congrFun h' p)
  choose x hx hxg using h'
  obtain ⟨a₀⟩ := l.nonempty_of_mem univ_mem |>.to_type
  let w : ∀ p, V p := fun p => if h : ∃ i, p ∈ U i then x h.choose ⟨p, h.choose_spec⟩ else g a₀ p
  have hw : ∀ i (p : U i), x i p = w p := fun i p => by
    have h : ∃ i, p.1 ∈ U i := ⟨i, p.2⟩
    obtain ⟨a, h1, h2⟩ := ((hxg i p).and (hxg _ ⟨p, h.choose_spec⟩)).exists
    simpa [w, h] using h1.symm.trans h2
  exact ⟨w, fun i => ⟨(funext (hw i) : x i = res (U i) w) ▸ hx i, fun p => hw i p ▸ hxg i p⟩⟩

theorem extend_of_finite {U : ι → Set Q} (hdir : Directed (· ⊆ ·) U)
    (hcov : ∀ p, ∃ i, p ∈ U i) {e : ∀ i, Set (∀ p : U i, V p)} (hfin : ∀ i, (e i).Finite)
    (hc : PairwiseCompatible U e) (K : ι) (z : ∀ p : U K, V p) (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ i, res (U i) g ∈ e i) ∧ res (U K) g = z := by
  classical
  have : Nonempty ι := ⟨K⟩
  choose c hcp using hcov
  -- extend `z` to a reading of one window that contains `U K` and the windows in `J`
  have key : ∀ J : Finset ι, ∃ g : ∀ p, V p, res (U K) g = z ∧ ∀ j ∈ J, res (U j) g ∈ e j := fun J => by
    obtain ⟨k, hk⟩ := hdir.finset_le (insert K J)
    obtain ⟨y, hy, hyz⟩ := exists_agree hc k K hz
    choose w hw hwy using fun i => exists_agree hc i k hy
    refine ⟨fun p => if h : p ∈ U k then y ⟨p, h⟩ else w (c p) ⟨p, hcp p⟩, funext fun p => ?_, fun j hj => ?_⟩
    · have := hk K (by simp) p.2
      simpa [res, this] using hyz p this p.2
    · convert hw j using 1
      funext p
      have := hk j (by simp [hj]) p.2
      simpa [res, this] using (hwy j p p.2 this).symm
  choose g hgz hg using key
  let l : Ultrafilter (Finset ι) := .of atTop
  have hl : (l : Filter (Finset ι)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := exists_limit l hfin g fun j => ⟨fun J => res (U j) (g J), by
    filter_upwards [hl (eventually_ge_atTop {j})] with J hJ using hg J j (hJ (by simp)),
    fun p => Eventually.of_forall fun _ => rfl⟩
  refine ⟨w, fun i => (hw i).1, funext fun p => ?_⟩
  obtain ⟨J, hJ⟩ := ((hw K).2 p).exists
  exact hJ.symm.trans (congrFun (hgz J) p)

theorem realized_canon_univ_of_finite {U : ι → Set Q} (hdir : Directed (· ⊆ ·) U)
    (hcov : ∀ p, ∃ i, p ∈ U i) (e : ∀ i, Set (∀ p : U i, V p)) (hfin : ∀ i, (e i).Finite)
    (hc : PairwiseCompatible U e) : Realized Set.univ U e (canon Set.univ U e) := by
  refine ⟨Set.subset_univ _, fun K => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 K
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend_of_finite hdir hcov hfin hc K z hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

theorem free_of_finite_windows_values [∀ p, Finite (V p)] {U : ι → Set Q} [∀ i, Finite (U i)]
    (hdir : Directed (· ⊆ ·) U) (hcov : ∀ p, ∃ i, p ∈ U i) (S : Set (∀ p, V p)) :
    FreeRealization S U :=
  fun e _ hc => ⟨_, realized_canon_univ_of_finite hdir hcov e (fun _ => Set.toFinite _) hc⟩

lemma W_directed : Directed (· ⊆ ·) (W (Q := Q)) := by
  classical
  intro F G
  exact ⟨F ∪ G, fun p hp => by simp [W] at hp ⊢; exact Or.inl hp,
    fun p hp => by simp [W] at hp ⊢; exact Or.inr hp⟩

/-! ## Boundary cases -/

theorem triangle_boundary :
    (∀ p, ∃ i, p ∈ JoinDependency.Examples.NoRunningIntersection.U i) ∧
    (∀ (e : ∀ i, Set (∀ p : JoinDependency.Examples.NoRunningIntersection.U i,
      Examples.NoRunningIntersection.B p)) i, (e i).Finite) ∧
    ¬ Directed (· ⊆ ·) JoinDependency.Examples.NoRunningIntersection.U ∧
    ¬ FreeRealization (V := Examples.NoRunningIntersection.B) Set.univ
      JoinDependency.Examples.NoRunningIntersection.U := by
  refine ⟨Agreement.Rejoining.Examples.Triangle.cover, fun e i => Set.toFinite _, ?_,
    Agreement.Rejoining.Examples.Triangle.univ_jd_not_free.2⟩
  intro h
  obtain ⟨k, h0, h1⟩ := h 0 1
  have a : (1 : Fin 3) ≠ k := h0 (show (1 : Fin 3) ≠ 0 by decide)
  have b : (0 : Fin 3) ≠ k := h1 (show (0 : Fin 3) ≠ 1 by decide)
  have c : (2 : Fin 3) ≠ k := h0 (show (2 : Fin 3) ≠ 0 by decide)
  fin_cases k <;> simp_all

theorem real_nat_zero_realized :
    Realized (V := fun _ : ℝ => ℕ) Set.univ W
      (fun F => {fun _ => 0}) (canon Set.univ W (fun F => {fun _ => 0})) := by
  refine realized_canon_univ_of_finite W_directed W_cover _ (fun _ => Set.finite_singleton _) ?_
  intro F G
  simp only [Cascade.Answer.Field, Set.image_singleton]
  rfl

end Cascade.Form.Glue.Windows.FiniteLocalSets
