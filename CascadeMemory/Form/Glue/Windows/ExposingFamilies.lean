import CascadeMemory.Form.Glue.Windows.ExactRealization
import CascadeMemory.Form.Glue.Windows.CompatibleWithoutWhole

/-!
# How many windows show that a reading lies in no whole

For a compatible family of local sets on a directed cover, in the full product, windows that countably many windows
cover never expose a reading: they can all be passed by an assignment extending it.  So an exposing family has at least
the least size of a family that is not countably covered.  For the labels of `Cofinality.labels` that size is exact,
and for every compatible family a cofinal family of windows exposes every reading that lies in no whole.  On a directed
cover of an uncountable set by finite windows the two sizes are `ℵ₁` and the number of points.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.ExposingFamilies

open JoinDependency Cofinality ExactRealization Cardinal
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- Each window of `J` lies, as a whole, in one of countably many windows. -/
def CountablyCovered (U : ι → Set P) (J : Set ι) : Prop :=
  ∃ c : ℕ → ι, ∀ j ∈ J, ∃ n, U j ⊆ U (c n)

/-- No assignment restricts to `z` on `U i` and to an allowed reading on each window of `J`. -/
def Exposes (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) (i : ι) (z : ∀ p : U i, V p) (J : Set ι) : Prop :=
  ¬ ∃ g, res (U i) g = z ∧ ∀ j ∈ J, res (U j) g ∈ e j

/-- Each window lies in a window of `J`. -/
def Cofinal (U : ι → Set P) (J : Set ι) : Prop := ∀ i, ∃ j ∈ J, U i ⊆ U j

/-- The least size of a family of windows with property `C`; `⊤` when no family has it. -/
noncomputable def leastSize (C : Set ι → Prop) : WithTop Cardinal := ⨅ (J) (_ : C J), (#J : WithTop Cardinal)

theorem leastSize_anti {C D : Set ι → Prop} (h : ∀ J, C J → D J) : leastSize D ≤ leastSize C :=
  le_iInf₂ fun J hJ => iInf₂_le J (h J hJ)

theorem countablyCovered_of_countable [Nonempty ι] {J : Set ι} (hJ : J.Countable) : CountablyCovered U J := by
  obtain rfl | hne := J.eq_empty_or_nonempty
  · exact ⟨fun _ => Classical.arbitrary ι, by simp⟩
  · obtain ⟨c, rfl⟩ := hJ.exists_eq_range hne
    exact ⟨c, by rintro _ ⟨n, rfl⟩; exact ⟨n, subset_rfl⟩⟩

theorem aleph_one_le_uncovered [Nonempty ι] : ((ℵ₁ : Cardinal) : WithTop Cardinal) ≤ leastSize (¬ CountablyCovered U ·) :=
  le_iInf₂ fun J hJ => WithTop.coe_le_coe.2 <| by
    rw [← succ_aleph0, Order.succ_le_iff, ← not_le, le_aleph0_iff_set_countable]
    exact fun h => hJ (countablyCovered_of_countable h)

theorem uncovered_eq_top_iff : leastSize (¬ CountablyCovered U ·) = ⊤ ↔ CountablyCofinal U := by
  simp only [leastSize, iInf_eq_top, WithTop.coe_ne_top, imp_false, not_not]
  exact ⟨fun h => (h Set.univ).imp fun _ h i => h i trivial, fun ⟨c, h⟩ _ => ⟨c, fun i _ => h i⟩⟩

/-! ## What a family of windows tests -/

theorem passes_of_covered {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) {J K : Set ι}
    (h : ∀ k ∈ K, ∃ j ∈ J, U k ⊆ U j) {g : ∀ p, V p} (hg : ∀ j ∈ J, res (U j) g ∈ e j) :
    ∀ k ∈ K, res (U k) g ∈ e k := fun k hk =>
  let ⟨j, hj, hkj⟩ := h k hk
  (subCompatible_of_pairwise hc k j hkj).le ⟨_, hg j hj, rfl⟩

theorem exists_chain (hd : Directed (· ⊆ ·) U) {J : Set ι} (hJ : CountablyCovered U J) (i : ι) :
    ∃ F : ℕ → ι, F 0 = i ∧ Monotone (U ∘ F) ∧ ∀ j ∈ J, ∃ n, U j ⊆ U (F n) := by
  obtain ⟨c, hc⟩ := hJ
  choose b hb hb' using hd
  let F : ℕ → ι := Nat.rec i fun n v => b v (c n)
  exact ⟨F, rfl, monotone_nat_of_le_succ fun n => hb (F n) (c n), fun j hj =>
    (hc j hj).elim fun n h => ⟨n + 1, h.trans (hb' (F n) (c n))⟩⟩

theorem not_exposes_of_countablyCovered (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) {i : ι} {z : ∀ p : U i, V p} (hz : z ∈ e i)
    {J : Set ι} (hJ : CountablyCovered U J) : ¬ Exposes U e i z J := by
  classical
  obtain ⟨F, rfl, hm, hF⟩ := exists_chain hd hJ i
  have ext : ∀ {n} {y : ∀ p : U (F n), V p} (g₀ : ∀ p, V p), ∃ g : ∀ p, V p, res (U (F n)) g = y ∧
      ∀ p ∉ U (F n), g p = g₀ p := fun {n y} g₀ =>
    ⟨fun p => if h : p ∈ U (F n) then y ⟨p, h⟩ else g₀ p, funext fun p => by simp [res], fun p h => by simp [h]⟩
  -- every value type is inhabited, by a reading that agrees with `z`
  choose w hw using hv
  choose x hx _ using fun p => exists_agree hc (w p) (F 0) hz
  obtain ⟨g₀, h₀, -⟩ := ext (y := z) fun p => x p ⟨p, hw p⟩
  have step : ∀ n (g : ∀ p, V p), res (U (F n)) g ∈ e (F n) →
      ∃ g', res (U (F (n + 1))) g' ∈ e (F (n + 1)) ∧ ∀ p ∈ U (F n), g' p = g p := fun n g hg => by
    obtain ⟨y, hy, hyg⟩ := (subCompatible_of_pairwise hc _ _ (hm n.le_succ)).ge hg
    obtain ⟨g', rfl, -⟩ := ext (y := y) g
    exact ⟨g', hy, fun p hp => congrFun hyg ⟨p, hp⟩⟩
  choose s hs hsa using step
  let G : ∀ n, {g : ∀ p, V p // res (U (F n)) g ∈ e (F n)} :=
    Nat.rec ⟨g₀, h₀ ▸ hz⟩ fun n g => ⟨s n g.1 g.2, hs n g.1 g.2⟩
  have hG : ∀ {n m}, n ≤ m → ∀ p ∈ U (F n), (G m).1 p = (G n).1 p := fun {n m} h p hp => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hsa m _ (G m).2 p (hm h hp)).trans ih
  let g : ∀ p, V p := fun p => if h : ∃ n, p ∈ U (F n) then (G (Nat.find h)).1 p else g₀ p
  have hg : ∀ n, res (U (F n)) g = res (U (F n)) (G n).1 := fun n => funext fun ⟨p, hp⟩ => by
    have h : ∃ n, p ∈ U (F n) := ⟨n, hp⟩
    simpa [res, g, h] using (hG (Nat.find_min' h hp) p (Nat.find_spec h)).symm
  refine not_not.2 ⟨g, (hg 0).trans h₀, passes_of_covered hc (J := Set.range F) (fun j hj => ?_) ?_⟩
  · obtain ⟨n, h⟩ := hF j hj
    exact ⟨_, ⟨n, rfl⟩, h⟩
  · rintro _ ⟨n, rfl⟩
    exact hg n ▸ (G n).2

theorem uncovered_le_exposing (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) {i : ι} {z : ∀ p : U i, V p} (hz : z ∈ e i) :
    leastSize (¬ CountablyCovered U ·) ≤ leastSize (Exposes U e i z) :=
  leastSize_anti fun _ h hJ => not_exposes_of_countablyCovered hd hv hc hz hJ h

theorem exposes_iff_of_cofinal {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) {J : Set ι}
    (hJ : Cofinal U J) {i : ι} {z : ∀ p : U i, V p} :
    Exposes U e i z J ↔ ¬ ∃ g, res (U i) g = z ∧ ∀ j, res (U j) g ∈ e j :=
  not_congr <| exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h j => passes_of_covered hc (K := Set.univ) (fun j _ => hJ j) h j trivial, fun h j _ => h j⟩

/-! ## The bound is attained by the labels -/

theorem exists_refuting_labels [Nonempty ι] (hd : Directed (· ⊆ ·) U) {J : Set ι} (hJ : ¬ CountablyCovered U J) :
    ∃ J', J ⊆ J' ∧ #J' = #J ∧
      ¬ ∃ g : P → ℕ × ι, ∀ j ∈ J', res (V := fun _ => ℕ × ι) (U j) g ∈ labels U (U j) := by
  classical
  have hinf : ℵ₀ ≤ #J := by
    by_contra h
    exact hJ (countablyCovered_of_countable ((le_aleph0_iff_set_countable).1 (not_le.1 h).le))
  choose b hb hb' using hd
  refine ⟨J ∪ Set.image2 b J J, Set.subset_union_left, le_antisymm ?_ (mk_le_mk_of_subset Set.subset_union_left), ?_⟩
  · exact (mk_union_le _ _).trans (add_le_of_le hinf le_rfl (mk_image2_le.trans (mul_eq_self hinf).le))
  rintro ⟨g, hg⟩
  -- the window named by a number holds every point of the windows in `J` that carries the number
  have share : ∀ m, ∃ a, ∀ j ∈ J, ∀ p ∈ U j, (g p).1 = m → p ∈ U a := fun m => by
    by_cases h : ∃ j ∈ J, ∃ p ∈ U j, (g p).1 = m
    · obtain ⟨j, hj, p, hp, rfl⟩ := h
      refine ⟨(g p).2, fun k hk q hq hqp => ?_⟩
      have := hg _ (Or.inr ⟨j, hj, k, hk, rfl⟩)
      have he : (g q).2 = (g p).2 := this.2.2 ⟨q, hb' j k hq⟩ ⟨p, hb j k hp⟩ hqp
      exact he ▸ this.2.1 ⟨q, hb' j k hq⟩
    · exact ⟨Classical.arbitrary ι, fun j hj p hp hm => (h ⟨j, hj, p, hp, hm⟩).elim⟩
  choose a ha using share
  choose c hc using fun n => (show Directed (· ⊆ ·) U from fun i j => ⟨b i j, hb i j, hb' i j⟩).finset_le
    ((Finset.range n).image a)
  refine hJ ⟨c, fun j hj => ?_⟩
  obtain ⟨n, hn⟩ := (hg j (Or.inl hj)).1
  exact ⟨n, fun p hp => hc n _ (Finset.mem_image_of_mem a (Finset.mem_range.2 (hn ⟨p, hp⟩))) (ha _ j hj p hp rfl)⟩

theorem labels_least_sizes (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i) {i : ι} {z : U i → ℕ × ι}
    (hz : z ∈ labels U (U i)) :
    leastSize (Exposes (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) i z) = leastSize (¬ CountablyCovered U ·) ∧
      leastSize (fun J => ¬ ∃ g : P → ℕ × ι, ∀ j ∈ J, res (V := fun _ => ℕ × ι) (U j) g ∈ labels U (U j)) =
        leastSize (¬ CountablyCovered U ·) := by
  have : Nonempty ι := ⟨i⟩
  have h1 := uncovered_le_exposing (V := fun _ => ℕ × ι) hd hv (labels_compatible U) hz
  have h2 := leastSize_anti (C := fun J => ¬ ∃ g : P → ℕ × ι, ∀ j ∈ J,
    res (V := fun _ => ℕ × ι) (U j) g ∈ labels U (U j))
    (D := Exposes (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) i z) fun J h ⟨g, hg⟩ => h ⟨g, hg.2⟩
  have h3 : leastSize (fun J => ¬ ∃ g : P → ℕ × ι, ∀ j ∈ J, res (V := fun _ => ℕ × ι) (U j) g ∈ labels U (U j)) ≤
      leastSize (¬ CountablyCovered U ·) := le_iInf₂ fun J hJ => by
    obtain ⟨J', -, hcard, hJ'⟩ := exists_refuting_labels hd hJ
    exact hcard ▸ iInf₂_le J' hJ'
  exact ⟨(h2.trans h3).antisymm h1, h3.antisymm (h1.trans h2)⟩

/-! ## Finite windows, and exhausting without cofinality -/

theorem exists_window_of_finite {κ : Type} [Nonempty κ] {c : κ → ι} (hd : Directed (· ⊆ ·) (U ∘ c)) {A : Set P}
    (hA : A.Finite) (h : A ⊆ ⋃ k, U (c k)) : ∃ k, A ⊆ U (c k) := by
  simpa using hd.exists_mem_subset_of_finset_subset_biUnion (s := hA.toFinset) (by simpa using h)

theorem countablyCovered_iff_of_finite [Nonempty ι] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (U i).Finite) {J : Set ι} : CountablyCovered U J ↔ (⋃ j ∈ J, U j).Countable := by
  refine ⟨fun ⟨c, hc⟩ => (Set.countable_iUnion fun n => (hfin (c n)).countable).mono <| Set.iUnion₂_subset fun j hj =>
    (hc j hj).elim fun n h => h.trans (Set.subset_iUnion (fun n => U (c n)) n), fun hT => ?_⟩
  have hw : ∀ s : Set P, s.Finite → ∃ i, s ⊆ U i := fun s hs =>
    exists_window_of_finite (c := id) hd hs fun p _ => Set.mem_iUnion.2 (hv p)
  choose! w hw using hw
  obtain ⟨c, hc⟩ := countablyCovered_of_countable (U := U) ((Set.countable_setOf_finite_subset hT).image w)
  exact ⟨c, fun j hj => (hc _ ⟨U j, ⟨hfin j, Set.subset_biUnion_of_mem hj⟩, rfl⟩).imp fun _ h => (hw _ (hfin j)).trans h⟩

theorem least_sizes_of_finite [Uncountable P] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (U i).Finite) :
    leastSize (¬ CountablyCovered U ·) = (ℵ₁ : Cardinal) ∧ leastSize (Cofinal U) = #P := by
  classical
  have : Nonempty ι := (hv (Classical.arbitrary P)).nonempty
  have hP : ℵ₀ < #P := aleph0_lt_mk_iff.2 ‹_›
  refine ⟨le_antisymm ?_ aleph_one_le_uncovered, le_antisymm ?_ (le_iInf₂ fun J hJ => WithTop.coe_le_coe.2 ?_)⟩
  · obtain ⟨T, hT⟩ := le_mk_iff_exists_set.1 (show ℵ₁ ≤ #P by rwa [← succ_aleph0, Order.succ_le_iff])
    choose w hw using hv
    refine (iInf₂_le (w '' T) fun h => ?_).trans (WithTop.coe_le_coe.2 (mk_image_le.trans hT.le))
    have := ((countablyCovered_iff_of_finite hd (fun p => ⟨w p, hw p⟩) hfin).1 h).mono
      (fun p hp => Set.mem_biUnion (Set.mem_image_of_mem w hp) (hw p) : T ⊆ _)
    exact absurd (le_aleph0_iff_set_countable.2 this) (by rw [hT]; exact aleph0_lt_aleph_one.not_ge)
  · choose w hw using fun s : Finset P => exists_window_of_finite (c := id) hd s.finite_toSet
      fun p _ => Set.mem_iUnion.2 (hv p)
    refine (iInf₂_le (Set.range w) fun i => ⟨_, ⟨(hfin i).toFinset, rfl⟩, ?_⟩).trans
      (WithTop.coe_le_coe.2 (mk_range_le.trans (mk_finset_of_infinite P).le))
    simpa using hw (hfin i).toFinset
  · by_contra h
    have hU : (Set.univ : Set P) ⊆ ⋃ j ∈ J, U j := fun p _ => by
      obtain ⟨i, hi⟩ := hv p
      obtain ⟨j, hj, hij⟩ := hJ i
      exact Set.mem_biUnion hj (hij hi)
    have h1 : #P ≤ #J * ⨆ j : J, #(U j) := by
      simpa using (mk_le_mk_of_subset hU).trans (mk_biUnion_le U J)
    have h2 : #P ≤ #J * ℵ₀ := h1.trans (mul_le_mul' le_rfl (ciSup_le' fun j => (hfin j).lt_aleph0.le))
    exact (h2.trans (mul_le_max_of_aleph0_le_right le_rfl)).not_gt (max_lt (not_le.1 h) hP)

open CompatibleWithoutWhole in
theorem exhausting_not_cofinal :
    ∃ c : ℕ → Inspection, Monotone (window ∘ c) ∧ (⋃ n, window (c n)) = Set.univ ∧ ¬ CountablyCofinal window := by
  refine ⟨fun n => ⟨Finset.range (n + 1), fun _ => n⟩, fun n m h x hx => ?_, Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.2 ⟨x.1, Or.inl (by simp)⟩, fun ⟨c, hc⟩ => ?_⟩
  · exact hx.imp (fun h' => by simp at h' ⊢; omega) fun h' => lt_of_lt_of_le h' h
  · obtain ⟨g, -, hg⟩ := countable_passes c (c 0) _ (exists_allowed (c 0))
    exact no_whole ⟨g, fun I => (hc I).elim fun n h => allowed_restrict h (hg n)⟩

end Cascade.Form.Glue.Windows.ExposingFamilies
