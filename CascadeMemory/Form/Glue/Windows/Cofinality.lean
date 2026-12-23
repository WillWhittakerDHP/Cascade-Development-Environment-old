import CascadeMemory.Form.Glue.Windows.FiniteLocalSets

/-!
# Countable cofinality for coordinate windows

Informal research file, based on Cascade development commit
94ef71f926aac1a348c7533cc949a4dddd9db985.  Uses the actual restriction,
compatibility, realization and free realization definitions.

The general inverse-system result is Henkin's.  For the converse here the
bonding maps must be literal restrictions on the prescribed windows.
A single family of labels (natural number, window index) suffices.
A reading extends over any family of windows that countably many windows
cover; the extension over all windows is the countably cofinal case.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.Cofinality

open Cascade.Answer JoinDependency Agreement.Rejoining.Factorization
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- A countable subfamily cofinal for inclusion, without requiring the
enumeration to be increasing.  A largest window may be repeated. -/
def CountablyCofinal (U : ι → Set P) : Prop :=
  ∃ c : ℕ → ι, ∀ i, ∃ n, U i ⊆ U (c n)

/-- Each window of `J` lies, as a whole, in one of countably many windows.  For the family of all windows this is
`CountablyCofinal`. -/
def CountablyCovered (U : ι → Set P) (J : Set ι) : Prop :=
  ∃ c : ℕ → ι, ∀ j ∈ J, ∃ n, U j ⊆ U (c n)

/-- At each point give a number and the name of a window containing it.
Only boundedly many numbers are used locally. Equal numbers name the same window. -/
def labels (U : ι → Set P) (A : Set P) : Set (A → ℕ × ι) :=
  {x | (∃ n : ℕ, ∀ p, (x p).1 < n) ∧ (∀ p, p.1 ∈ U (x p).2) ∧
    ∀ p q, (x p).1 = (x q).1 → (x p).2 = (x q).2}

theorem labels_nonempty (U : ι → Set P) (i : ι) : (labels U (U i)).Nonempty :=
  ⟨fun _ => (0, i), ⟨1, fun _ => Nat.zero_lt_one⟩, fun p => p.2, fun _ _ _ => rfl⟩

/-- On any subwindow the allowable labels are exactly the restrictions.
Use one fresh number for all added points, naming the larger window. -/
theorem labels_image (U : ι → Set P) (i : ι) {A : Set P} (h : A ⊆ U i) :
    Field (labels U (U i)) (resSub (V := fun _ => ℕ × ι) h) = labels U A := by
  classical
  ext z
  constructor
  · rintro ⟨x, ⟨⟨n, hn⟩, hm, he⟩, rfl⟩
    exact ⟨⟨n, fun p => hn ⟨p.1, h p.2⟩⟩, fun p => hm ⟨p.1, h p.2⟩,
      fun p q => he ⟨p.1, h p.2⟩ ⟨q.1, h q.2⟩⟩
  · rintro ⟨⟨n, hn⟩, hm, he⟩
    let y : U i → ℕ × ι := fun p => if hp : p.1 ∈ A then z ⟨p.1, hp⟩ else (n, i)
    refine ⟨y, ⟨⟨n+1, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using Nat.lt_succ_of_lt (hn ⟨p.1, hp⟩)
      · simp [y, hp]
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using hm ⟨p.1, hp⟩
      · simpa only [y, dif_neg hp] using p.2
    · intro p q
      by_cases hp : p.1 ∈ A
      · by_cases hq : q.1 ∈ A
        · simpa only [y, dif_pos hp, dif_pos hq] using he ⟨p.1, hp⟩ ⟨q.1, hq⟩
        · simp only [y, dif_pos hp, dif_neg hq]
          exact fun h' => False.elim ((hn ⟨p.1, hp⟩).ne h')
      · by_cases hq : q.1 ∈ A
        · simp only [y, dif_neg hp, dif_pos hq]
          exact fun h' => False.elim ((hn ⟨q.1, hq⟩).ne h'.symm)
        · simp [y, hp, hq]
    · funext p
      simp [resSub, y, p.2]

theorem labels_compatible (U : ι → Set P) :
    PairwiseCompatible (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) :=
  fun i j => (labels_image U i Set.inter_subset_left).trans
    (labels_image U j Set.inter_subset_right).symm

theorem labels_attainable (U : ι → Set P) :
    LocallyAttainable (V := fun _ => ℕ × ι) Set.univ U (fun i => labels U (U i)) := by
  classical
  intro i x _
  exact ⟨fun p => if hp : p ∈ U i then x ⟨p, hp⟩ else (0, i), trivial,
    funext fun p => by simp [res, p.2]⟩

/-- One whole in this particular example forces countable cofinality. -/
theorem cofinal_of_labels [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) {g : P → ℕ × ι}
    (hg : ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i)) :
    CountablyCofinal U := by
  classical
  have share : ∀ p q, (g p).1 = (g q).1 → q ∈ U (g p).2 := by
    intro p q hpq
    obtain ⟨i, hi⟩ := hv p
    obtain ⟨j, hj⟩ := hv q
    obtain ⟨k, hk, hk'⟩ := hd i j
    have he : (g p).2 = (g q).2 := (hg k).2.2 ⟨p, hk hi⟩ ⟨q, hk' hj⟩ hpq
    rw [he]
    exact (hg k).2.1 ⟨q, hk' hj⟩
  have bound : ∀ n : ℕ, ∃ i, ∀ p, (g p).1 < n → p ∈ U i := by
    intro n
    induction n with
    | zero => exact ⟨Classical.arbitrary ι, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases h : ∃ p, (g p).1 = n
      · obtain ⟨p, hp⟩ := h
        obtain ⟨k, hk, hk'⟩ := hd i (g p).2
        refine ⟨k, fun q hq => ?_⟩
        rcases (Nat.le_of_lt_succ hq).eq_or_lt with he | hl
        · exact hk' (share p q (hp.trans he.symm))
        · exact hk (hi q hl)
      · refine ⟨i, fun q hq => hi q ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hq) (fun he => h ⟨q, he⟩)
  choose c hc using bound
  refine ⟨c, fun i => ?_⟩
  obtain ⟨n, hn⟩ := (hg i).1
  exact ⟨n, fun p hp => hc n p (hn ⟨p, hp⟩)⟩

/-! ## Extension along an increasing sequence -/

theorem exists_chain (hd : Directed (· ⊆ ·) U) {J : Set ι} (hJ : CountablyCovered U J) (i : ι) :
    ∃ F : ℕ → ι, F 0 = i ∧ Monotone (U ∘ F) ∧ ∀ j ∈ J, ∃ n, U j ⊆ U (F n) := by
  obtain ⟨c, hc⟩ := hJ
  choose b hb hb' using hd
  let F : ℕ → ι := Nat.rec i fun n v => b v (c n)
  exact ⟨F, rfl, monotone_nat_of_le_succ fun n => hb (F n) (c n), fun j hj =>
    (hc j hj).elim fun n h => ⟨n + 1, h.trans (hb' (F n) (c n))⟩⟩

/-- Start with a specified window, then include each term of a cofinal
sequence in turn. Directedness makes the resulting sequence increasing. -/
lemma cofinal_chain (hd : Directed (· ⊆ ·) U) (h : CountablyCofinal U) (K : ι) :
    ∃ F : ℕ → ι, F 0 = K ∧ Monotone (fun n => U (F n)) ∧
      ∀ i, ∃ n, U i ⊆ U (F n) := by
  simpa [Function.comp_def] using exists_chain hd (J := Set.univ) (h.imp fun _ h i _ => h i) K

theorem extend_over (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {J : Set ι} (hJ : CountablyCovered U J) {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) (K : ι) {z : ∀ p : U K, V p} (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ j ∈ J, res (U j) g ∈ e j) ∧ res (U K) g = z := by
  classical
  obtain ⟨F, rfl, hm, hF⟩ := exists_chain hd hJ K
  have ext : ∀ {n} (y : ∀ p : U (F n), V p) (g₀ : ∀ p, V p), ∃ g : ∀ p, V p, res (U (F n)) g = y := fun y g₀ =>
    ⟨fun p => if h : p ∈ U (F _) then y ⟨p, h⟩ else g₀ p, funext fun p => by simp [res]⟩
  -- every value type is inhabited, by a reading that agrees with `z`
  choose w hw using hv
  choose x hx _ using fun p => exists_agree hc (w p) (F 0) hz
  obtain ⟨g₀, h₀⟩ := ext z fun p => x p ⟨p, hw p⟩
  have step : ∀ n (g : ∀ p, V p), res (U (F n)) g ∈ e (F n) →
      ∃ g', res (U (F (n + 1))) g' ∈ e (F (n + 1)) ∧ ∀ p ∈ U (F n), g' p = g p := fun n g hg => by
    obtain ⟨y, hy, hyg⟩ := exists_agree hc (F (n + 1)) (F n) hg
    obtain ⟨g', rfl⟩ := ext y g
    exact ⟨g', hy, fun p hp => hyg p (hm n.le_succ hp) hp⟩
  choose s hs hsa using step
  let G : ∀ n, {g : ∀ p, V p // res (U (F n)) g ∈ e (F n)} :=
    Nat.rec ⟨g₀, h₀ ▸ hz⟩ fun n g => ⟨s n g.1 g.2, hs n g.1 g.2⟩
  have hG : ∀ {n m}, n ≤ m → ∀ p ∈ U (F n), (G m).1 p = (G n).1 p := fun {n m} h p hp => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hsa m _ (G m).2 p (hm h hp)).trans ih
  let g : ∀ p, V p := fun p => if h : ∃ n, p ∈ U (F n) then (G (Nat.find h)).1 p else g₀ p
  have hg : ∀ n, ∀ p ∈ U (F n), g p = (G n).1 p := fun n p hp => by
    have h : ∃ n, p ∈ U (F n) := ⟨n, hp⟩
    simpa [g, h] using (hG (Nat.find_min' h hp) p (Nat.find_spec h)).symm
  refine ⟨g, fun j hj => ?_, h₀ ▸ funext fun p => hg 0 p p.2⟩
  obtain ⟨n, hn⟩ := hF j hj
  obtain ⟨y, hy, he⟩ := exists_agree hc j (F n) (G n).2
  exact (funext fun p => (hg n p (hn p.2)).trans (he p p.2 (hn p.2)).symm : res (U j) g = y) ▸ hy

/-- Every specified local possibility extends. No size restriction on the
windows, the value types or the sets of admitted readings. -/
theorem extend (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) (K : ι) {z : ∀ p : U K, V p} (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ i, res (U i) g ∈ e i) ∧ res (U K) g = z := by
  simpa using extend_over hd hv (J := Set.univ) (h.imp fun _ h i _ => h i) hc K hz

theorem free_of_cofinal (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) (S : Set (∀ p, V p)) : FreeRealization S U := by
  intro e _ hc
  refine ⟨canon Set.univ U e, Set.subset_univ _, fun i => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.2 i
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend hd hv h hc i hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

/-- One designated test family has a whole iff every value type admits
exact realization on this cover. -/
theorem cofinal_iff_one_test [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    CountablyCofinal U ↔
      ∃ g : P → ℕ × ι, ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i) := by
  constructor
  · intro h
    let i := Classical.arbitrary ι
    obtain ⟨z, hz⟩ := labels_nonempty U i
    obtain ⟨g, hg, _⟩ := extend hd hv h (labels_compatible U) i hz
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact cofinal_of_labels hd hv hg

/-- Universal free realization characterizes countable cofinality on
nonempty directed covers, with literal coordinate restrictions. -/
theorem universal_free_iff [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ V : P → Type, FreeRealization (V := V) Set.univ U) ↔ CountablyCofinal U := by
  constructor
  · intro h
    obtain ⟨G, _, hG⟩ := h (fun _ => ℕ × ι) _ (labels_attainable U) (labels_compatible U)
    -- B065 repair: state `hG` in beta-reduced form so that `rw` finds it (Lean 4.36).
    have hG : ∀ j, Field G (res (V := fun _ => ℕ × ι) (U j)) = labels U (U j) := hG
    let i := Classical.arbitrary ι
    obtain ⟨x, hx⟩ := labels_nonempty U i
    rw [← hG i] at hx
    obtain ⟨g, hg, _⟩ := hx
    apply (cofinal_iff_one_test hd hv).mpr
    refine ⟨g, fun j => ?_⟩
    rw [← hG j]
    exact ⟨g, hg, rfl⟩
  · exact fun h _ => free_of_cofinal hd hv h _

end Cascade.Form.Glue.Windows.Cofinality
