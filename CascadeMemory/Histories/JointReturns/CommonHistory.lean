import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Histories.JointReturns.SharedOccurrences
import CascadeMemory.Inquiry.Wanted

/-!
# A common history for several records

Finitely many observers `i`, each recording in order every occurrence of the kinds in `A i` and nothing
else.  `exists_merge_iff` settles two records.  For any finite number, `common_iff` adds to pairwise
agreement that the orders of the records, taken together, have no cycle.  `locally_common_suffices_iff`
says for which alphabets a common history for every `k` of the records gives one for all of them, and
`pairwise_suffices_iff` is the case of two.  `Examples.ThreeRecords` agree in pairs and have no common
history.  `Examples.FourRecords` are watched so that agreement in pairs suffices, and yet sets of possible
records that agree in pairs need not combine; `possibleRecordsCombine` asks when they do.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

variable {L ι : Type}

/-- Each record contains only kinds its observer watches.  With `Common`, the convention is that an
observer misses no occurrence of a kind it watches: what is absent from `u i` did not happen. -/
def Over (A : ι → L → Prop) (u : ι → List L) : Prop := ∀ i, ∀ x ∈ u i, A i x

/-- One history from which every observer in `S` would have made its record. -/
def Common (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (u : ι → List L) (S : Set ι) : Prop :=
  ∃ w : List L, ∀ i ∈ S, proj (A i) w = u i

/-- Each two records agree, in order, on the kinds both observers watch. -/
def PairwiseAgree (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (u : ι → List L) : Prop :=
  ∀ i j, proj (A j) (u i) = proj (A i) (u j)

/-- `R i` holds the records observer `i` may have made.  Each of them agrees, on what both watch, with some
record any other observer may have made. -/
def PossiblePairwise (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (R : ι → Set (List L)) : Prop :=
  ∀ i j, ∀ u ∈ R i, ∃ v ∈ R j, proj (A j) u = proj (A i) v

/-- The occurrence `(x, n)` is the `n`-th `x`, counted from `0`.  Both occur in `w`, `p` before `q`: some
beginning of `w` contains `p` and not yet `q`. -/
def Before [DecidableEq L] (w : List L) (p q : L × ℕ) : Prop :=
  ∃ s, s <+: w ∧ p.2 < s.count p.1 ∧ s.count q.1 ≤ q.2 ∧ q.2 < w.count q.1

/-- Some record has `p` before `q`. -/
def Precedes [DecidableEq L] (u : ι → List L) (p q : L × ℕ) : Prop := ∃ i, Before (u i) p q

/-- A circle of `n` kinds: each neighbouring pair is watched by a common observer, and nobody watches
more of the circle than one neighbouring pair. -/
structure Circuit (A : ι → L → Prop) (n : ℕ) (c : ZMod n → L) : Prop where
  injective : Function.Injective c
  linked : ∀ t, ∃ i, A i (c t) ∧ A i (c (t + 1))
  narrow : ∀ i, ∃ e, ∀ t, A i (c t) → t = e ∨ t = e + 1

section Before
variable [DecidableEq L] {w : List L} {p q r : L × ℕ}

theorem Before.left (h : Before w p q) : p.2 < w.count p.1 := by
  obtain ⟨s, hs, h1, -, -⟩ := h
  exact h1.trans_le (hs.sublist.count_le _)

theorem Before.right (h : Before w p q) : q.2 < w.count q.1 := by
  obtain ⟨s, -, -, -, h⟩ := h; exact h

theorem mem_of_lt_count (h : p.2 < w.count p.1) : p.1 ∈ w :=
  List.count_pos_iff.1 (Nat.zero_lt_of_lt h)

theorem not_before_self : ¬ Before w p p := by
  rintro ⟨s, -, h1, h2, -⟩; omega

theorem Before.trans (h : Before w p q) (h' : Before w q r) : Before w p r := by
  obtain ⟨s, hs, h1, h2, -⟩ := h
  obtain ⟨t, ht, h3, h4, h5⟩ := h'
  rcases List.prefix_or_prefix_of_prefix hs ht with hst | hts
  · exact ⟨t, ht, h1.trans_le (hst.sublist.count_le _), h4, h5⟩
  · have := hts.sublist.count_le q.1
    omega

theorem not_transGen_before : ¬ Relation.TransGen (Before w) p p := by
  have : ∀ {q}, Relation.TransGen (Before w) p q → Before w p q := by
    intro q h
    induction h with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  exact fun h => not_before_self (this h)

theorem before_or_before (hp : p.2 < w.count p.1) (hq : q.2 < w.count q.1) (hne : p ≠ q) :
    Before w p q ∨ Before w q p := by
  induction w using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton w a ih =>
    have up : ∀ {p q}, Before w p q → Before (w ++ [a]) p q := fun ⟨s, hs, h1, h2, h3⟩ =>
      ⟨s, hs.trans (List.prefix_append _ _), h1, h2, h3.trans_le (by simp)⟩
    by_cases hp' : p.2 < w.count p.1 <;> by_cases hq' : q.2 < w.count q.1
    · exact (ih hp' hq').imp up up
    · exact Or.inl ⟨w, List.prefix_append _ _, hp', by omega, hq⟩
    · exact Or.inr ⟨w, List.prefix_append _ _, hq', by omega, hp⟩
    · exfalso
      obtain ⟨x, n⟩ := p
      obtain ⟨y, m⟩ := q
      simp only [List.count_append, List.count_singleton, beq_iff_eq] at hp hq hp' hq'
      split_ifs at hp hq with hx hy
      · subst hx; subst hy
        exact hne (Prod.ext rfl (by dsimp only; omega))
      all_goals omega

theorem before_proj {P : L → Prop} [DecidablePred P] (hp : P p.1) (hq : P q.1) :
    Before (proj P w) p q ↔ Before w p q := by
  have hc : ∀ {x} (s : List L), P x → (proj P s).count x = s.count x := fun s hx =>
    List.count_filter (by simpa using hx)
  constructor
  · rintro ⟨s, ⟨t, ht⟩, h1, h2, h3⟩
    obtain ⟨s', t', rfl, rfl, -⟩ := List.filter_eq_append_iff.1 ht.symm
    exact ⟨s', List.prefix_append _ _, (hc s' hp) ▸ h1, (hc s' hq) ▸ h2, (hc _ hq) ▸ h3⟩
  · rintro ⟨s, ⟨t, rfl⟩, h1, h2, h3⟩
    exact ⟨proj P s, ⟨proj P t, (proj_append P s t).symm⟩, (hc s hp).symm ▸ h1, (hc s hq).symm ▸ h2,
      (hc _ hq).symm ▸ h3⟩

theorem Before.cons (x : L) (h : Before w p q) :
    Before (x :: w) (p.1, p.2 + if x == p.1 then 1 else 0) (q.1, q.2 + if x == q.1 then 1 else 0) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := h
  refine ⟨x :: s, (List.prefix_cons_inj x).2 hs, ?_, ?_, ?_⟩ <;> simp only [List.count_cons] <;> omega

end Before

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {u : ι → List L}

theorem Common.mono {S T : Set ι} (h : S ⊆ T) : Common A u T → Common A u S :=
  fun ⟨w, hw⟩ => ⟨w, fun i hi => hw i (h hi)⟩

theorem common_pair_iff (hu : Over A u) (i j : ι) :
    Common A u {i, j} ↔ proj (A j) (u i) = proj (A i) (u j) := by
  rw [← exists_merge_iff (A i) (A j) (u i) (u j) (hu i) (hu j)]
  simp [Common]

section
variable [DecidableEq L]

theorem before_iff_of_agree (hu : Over A u) (ha : PairwiseAgree A u) {i j : ι} {p q : L × ℕ}
    (h : Before (u i) p q) (hp : A j p.1) (hq : A j q.1) : Before (u j) p q := by
  have hpi := hu i _ (mem_of_lt_count h.left)
  have hqi := hu i _ (mem_of_lt_count h.right)
  rw [← before_proj hpi hqi, ← ha i j, before_proj hp hq]
  exact h

theorem Common.not_transGen (hu : Over A u) {S : Set ι} (h : Common A u S) (p : L × ℕ) :
    ¬ Relation.TransGen (fun p q => ∃ i ∈ S, Before (u i) p q) p p := by
  obtain ⟨w, hw⟩ := h
  refine fun hc => not_transGen_before (w := w) (Relation.TransGen.mono ?_ _ _ hc)
  rintro p q ⟨i, hi, h⟩
  have hp := hu i _ (mem_of_lt_count h.left)
  have hq := hu i _ (mem_of_lt_count h.right)
  rwa [← hw i hi, before_proj hp hq] at h

/-- An occurrence every observer of its kind has first. -/
private theorem exists_next [Finite ι] (ha : PairwiseAgree A u)
    (hc : ∀ p, ¬ Relation.TransGen (Precedes u) p p) (hne : ∃ i, u i ≠ []) :
    ∃ x, (∃ i t, u i = x :: t) ∧ ∀ j, A j x → ∃ t, u j = x :: t := by
  let H : Set L := {x | ∃ i t, u i = x :: t}
  have hfin : H.Finite := by
    refine (Set.finite_range fun i => (u i).head?).preimage (f := some)
      (Option.some_injective L).injOn |>.subset ?_
    rintro x ⟨i, t, h⟩
    exact ⟨i, by simp [h]⟩
  have : Finite H := hfin
  let R : H → H → Prop := fun y x => Relation.TransGen (Precedes u) (y.1, 0) (x.1, 0)
  have : IsTrans H R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl R := ⟨fun x => hc _⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨y, t, hy⟩ := List.exists_cons_of_ne_nil hi
  obtain ⟨⟨x, i, t, hx⟩, -, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨⟨y, i, t, hy⟩, trivial⟩
  refine ⟨x, ⟨i, t, hx⟩, fun j hj => ?_⟩
  have hmem : x ∈ u j := by
    have : x ∈ proj (A i) (u j) := by
      rw [← ha i j]; simp [proj, hx, hj]
    exact (List.mem_filter.1 this).1
  obtain ⟨z, t', hz⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  by_cases hzx : z = x
  · exact ⟨t', hzx ▸ hz⟩
  · refine absurd (Relation.TransGen.single ⟨j, [z], ?_, ?_, ?_, ?_⟩) (hmin ⟨z, j, t', hz⟩ trivial)
    · simp [hz]
    · simp
    · simp [hzx]
    · exact List.count_pos_iff.2 hmem

theorem common_iff [Finite ι] (hu : Over A u) :
    Common A u Set.univ ↔ PairwiseAgree A u ∧ ∀ p, ¬ Relation.TransGen (Precedes u) p p := by
  constructor
  · intro h
    refine ⟨fun i j => (common_pair_iff hu i j).1 (h.mono (Set.subset_univ _)), fun p hp => ?_⟩
    exact h.not_transGen hu p (Relation.TransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨i, trivial, hi⟩) _ _ hp)
  · rintro ⟨ha, hc⟩
    have := Fintype.ofFinite ι
    induction hN : ∑ i, (u i).length using Nat.strong_induction_on generalizing u with
    | _ N ih =>
      by_cases hne : ∃ i, u i ≠ []
      swap
      · push Not at hne
        exact ⟨[], fun i _ => (hne i).symm⟩
      obtain ⟨x, ⟨i₀, t₀, h₀⟩, hx⟩ := exists_next ha hc hne
      have hA₀ : A i₀ x := hu i₀ x (by simp [h₀])
      let v : ι → List L := fun i => if A i x then (u i).tail else u i
      have hv : ∀ i, A i x → u i = x :: v i := fun i hi => by
        obtain ⟨t, ht⟩ := hx i hi
        simp [v, hi, ht]
      have hv' : ∀ i, ¬ A i x → u i = v i := fun i hi => by simp [v, hi]
      have hvu : Over A v := fun i y hy => hu i y (by
        by_cases hi : A i x
        · rw [hv i hi]; exact List.mem_cons_of_mem _ hy
        · rwa [hv' i hi])
      obtain ⟨w, hw⟩ := ih (∑ i, (v i).length) (by
          rw [← hN]
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
          · by_cases hi : A i x
            · rw [hv i hi]; simp
            · rw [hv' i hi]
          · rw [hv i₀ hA₀]; simp) hvu (fun i j => by
          have h := ha i j
          by_cases hi : A i x <;> by_cases hj : A j x
          · rw [hv i hi, hv j hj, proj_cons_pos _ hj, proj_cons_pos _ hi] at h
            exact (List.cons.inj h).2
          · rwa [hv i hi, hv' j hj, proj_cons_neg _ hj] at h
          · rwa [hv' i hi, hv j hj, proj_cons_neg _ hi] at h
          · rwa [hv' i hi, hv' j hj] at h) (fun p hp => by
          refine hc (p.1, p.2 + if x == p.1 then 1 else 0) ?_
          refine Relation.TransGen.lift
            (fun p : L × ℕ => (p.1, p.2 + if x == p.1 then 1 else 0)) ?_ _ _ hp
          rintro p q ⟨i, h⟩
          refine ⟨i, ?_⟩
          by_cases hi : A i x
          · rw [hv i hi]; exact h.cons x
          · have hp' : x ≠ p.1 := fun e => hi (e ▸ hvu i _ (mem_of_lt_count h.left))
            have hq' : x ≠ q.1 := fun e => hi (e ▸ hvu i _ (mem_of_lt_count h.right))
            rw [hv' i hi]
            simpa [hp', hq'] using h) rfl
      refine ⟨x :: w, fun i _ => ?_⟩
      by_cases hi : A i x
      · rw [proj_cons_pos _ hi, hw i trivial, ← hv i hi]
      · rw [proj_cons_neg _ hi, hw i trivial, ← hv' i hi]

end

/-! ### Circuits of kinds -/

section Cycles
variable {O : Type} {r : O → O → Prop}

private theorem cycle_of_path {n : ℕ} (hn : 0 < n) (h : ℕ → O) (hr : ∀ t < n, r (h t) (h (t + 1)))
    (he : h n = h 0) : ∃ f : ZMod n → O, ∀ t, r (f t) (f (t + 1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun t => h t.val, fun t => ?_⟩
  have ht := ZMod.val_lt t
  have hv : (t + 1).val = (t.val + 1) % n := by
    rw [← ZMod.val_natCast n (t.val + 1)]; simp
  have := hr _ ht
  simp only [hv]
  rcases Nat.lt_or_ge (t.val + 1) n with hlt | hge
  · rwa [Nat.mod_eq_of_lt hlt]
  · have e : t.val + 1 = n := by omega
    rw [e, Nat.mod_self, ← he]
    rwa [e] at this

private theorem path_of_transGen {p q : O} (h : Relation.TransGen r p q) :
    ∃ n > 0, ∃ g : ℕ → O, g 0 = p ∧ g n = q ∧ ∀ t < n, r (g t) (g (t + 1)) := by
  induction h with
  | @single q h =>
    exact ⟨1, one_pos, fun t => if t = 0 then p else q, by simp, by simp, fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa using h⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn, g, h0, h1, hg⟩ := ih
    refine ⟨n + 1, by omega, fun t => if t ≤ n then g t else c, by simp [h0], by simp, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t n with hlt | hge
    · simpa [hlt.le, Nat.succ_le_iff.2 hlt] using hg t hlt
    · obtain rfl : t = n := by omega
      simpa [h1] using hbc

private theorem transGen_of_cycle {n : ℕ} (hn : 0 < n) {f : ZMod n → O}
    (hf : ∀ t, r (f t) (f (t + 1))) : Relation.TransGen r (f 0) (f 0) := by
  have : ∀ m : ℕ, Relation.TransGen r (f 0) (f ((m + 1 : ℕ) : ZMod n)) := by
    intro m
    induction m with
    | zero => simpa using Relation.TransGen.single (hf 0)
    | succ m ih => exact ih.tail (by simpa using hf ((m + 1 : ℕ) : ZMod n))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [ZMod.natCast_self] using this m

/-- A shortest cycle has no shortcut. -/
private theorem exists_shortest_cycle {p : O} (h : Relation.TransGen r p p) :
    ∃ n > 0, ∃ f : ZMod n → O, (∀ t, r (f t) (f (t + 1))) ∧
      ∀ (s : ZMod n) (j : ℕ), 2 ≤ j → j + 2 ≤ n →
        f s ≠ f (s + j) ∧ ¬ r (f s) (f (s + j)) ∧ ¬ r (f (s + j)) (f s) := by
  classical
  have hex : ∃ n, 0 < n ∧ ∃ f : ZMod n → O, ∀ t, r (f t) (f (t + 1)) := by
    obtain ⟨n, hn, g, h0, h1, hg⟩ := path_of_transGen h
    exact ⟨n, hn, cycle_of_path hn g hg (h1.trans h0.symm)⟩
  obtain ⟨hn, f, hf⟩ := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → m < Nat.find hex → ¬ ∃ f : ZMod m → O, ∀ t, r (f t) (f (t + 1)) :=
    fun m hm hlt hc => Nat.find_min hex hlt ⟨hm, hc⟩
  generalize Nat.find hex = n at *
  have step : ∀ (s : ZMod n) (t : ℕ), r (f (s + t)) (f (s + (t + 1 : ℕ))) := fun s t => by
    simpa [add_assoc] using hf (s + t)
  refine ⟨n, hn, f, hf, fun s j hj hjn => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩⟩
  · exact hmin j (by omega) (by omega) (cycle_of_path (by omega) (fun t => f (s + t))
      (fun t _ => step s t) (by simpa using e.symm))
  · refine hmin (n - j + 1) (by omega) (by omega) (cycle_of_path (by omega)
      (fun t => if t = 0 then f s else f (s + (j + (t - 1) : ℕ))) (fun t ht => ?_) ?_)
    · rcases Nat.eq_zero_or_pos t with rfl | h0
      · simpa using e
      · have := step s (j + (t - 1))
        rw [show j + (t - 1) + 1 = j + (t + 1 - 1) by omega] at this
        simpa only [h0.ne', ite_false, Nat.succ_ne_zero] using this
    · have : j + (n - j + 1 - 1) = n := by omega
      simp only [Nat.succ_ne_zero, ite_false, ite_true, this]
      simp
  · refine hmin (j + 1) (by omega) (by omega) (cycle_of_path (by omega)
      (fun t => if t ≤ j then f (s + t) else f s) (fun t ht => ?_) (by simp))
    rcases Nat.lt_or_ge t j with hlt | hge
    · simpa only [hlt.le, Nat.succ_le_iff.2 hlt, ite_true] using step s t
    · obtain rfl : t = j := by omega
      simpa using e

end Cycles

private theorem around {n : ℕ} (hn : 3 ≤ n) (s t : ZMod n) :
    t = s ∨ t = s + 1 ∨ t + 1 = s ∨ ∃ j : ℕ, 2 ≤ j ∧ j + 2 ≤ n ∧ t = s + j := by
  have : NeZero n := ⟨by omega⟩
  have hlt := ZMod.val_lt (t - s)
  have ht : t = s + ((t - s).val : ℕ) := by simp
  generalize (t - s).val = j at *
  subst ht
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j <;> simp
  · rcases Nat.lt_or_ge n (j + 2) with h' | h'
    · right; right; left
      have : ((j + 1 : ℕ) : ZMod n) = 0 := by
        rw [show j + 1 = n by omega]; simp
      rw [add_assoc]; simpa using this
    · exact Or.inr (Or.inr (Or.inr ⟨j, h, h', rfl⟩))

private theorem Circuit.at_end {n : ℕ} (hn : 3 ≤ n) {t e : ZMod n}
    (h : t = e ∨ t = e + 1) (h' : t + 1 = e ∨ t + 1 = e + 1) : t = e := by
  have : Fact (1 < n) := ⟨by omega⟩
  rcases h with rfl | rfl
  · rfl
  · rcases h' with h' | h'
    · exfalso
      have h2 : ((2 : ℕ) : ZMod n) = 0 := by
        have : e + 2 = e := by linear_combination h'
        simpa using this
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
    · simp at h'

/-- Records on a circuit, each putting its pair in the order of the circle. -/
private theorem Circuit.counterexample [DecidableEq L] {n k : ℕ} {c : ZMod n → L} (h : Circuit A n c)
    (hn : 3 ≤ n) (hk : k < n) : ∃ u : ι → List L, Over A u ∧
      (∀ S : Finset ι, S.card ≤ k → Common A u S) ∧ ¬ Common A u Set.univ := by
  have : NeZero n := ⟨by omega⟩
  choose e he using h.narrow
  let u : ι → List L := fun i => proj (A i) ([e i, e i + 1].map c)
  have hu : Over A u := fun i x hx => by simpa using (List.mem_filter.1 hx).2
  have hend : ∀ i t, A i (c t) → A i (c (t + 1)) → t = e i := fun i t h1 h2 =>
    Circuit.at_end hn (he i _ h1) (he i _ h2)
  refine ⟨u, hu, fun S hS => ?_, fun hw => ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, ∀ i ∈ S, ¬ (A i (c t) ∧ A i (c (t + 1))) := by
      by_contra hcon
      push Not at hcon
      choose g hg using hcon
      have hinj : Function.Injective g := fun a b hab => by
        rw [hend _ a (hg a).2.1 (hg a).2.2, hend _ b (hg b).2.1 (hg b).2.2, hab]
      have := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun t _ => (hg t).1) hinj.injOn
      simp only [Finset.card_univ, ZMod.card] at this
      omega
    let l : List (ZMod n) := (List.range n).map fun m => t + 1 + (m : ℕ)
    have hmem : ∀ s, s ∈ l := fun s =>
      List.mem_map.2 ⟨(s - (t + 1)).val, List.mem_range.2 (ZMod.val_lt _), by simp⟩
    have hnd : l.Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      have := add_left_cancel hab
      have := congrArg ZMod.val this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 ha),
        Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this
    have hpair : ∀ s, s ≠ t → [s, s + 1].Sublist l := fun s hs => by
      have hlt := ZMod.val_lt (s - (t + 1))
      have hs' : s = t + 1 + ((s - (t + 1)).val : ℕ) := by simp
      generalize (s - (t + 1)).val = m at *
      have hm : m + 1 ≠ n := fun hm => hs (by
        rw [hs', add_assoc]
        have : ((m + 1 : ℕ) : ZMod n) = 0 := by rw [hm]; simp
        rw [add_comm (1 : ZMod n)]
        simpa using this)
      have h1 : [m, m + 1].Sublist (List.range (m + 2)) := by
        rw [List.range_succ, List.range_succ, List.append_assoc]
        exact List.sublist_append_right _ _
      have h2 := (h1.trans (List.range_sublist.2 (show m + 2 ≤ n by omega))).map
        fun m : ℕ => t + 1 + (m : ZMod n)
      rw [hs']
      simpa [l, add_assoc] using h2
    refine ⟨l.map c, fun i hi => ?_⟩
    let P : ZMod n → Bool := fun s => decide (A i (c s))
    have hP : ∀ l : List (ZMod n), proj (A i) (l.map c) = (l.filter P).map c := fun l => by
      simp only [proj, List.filter_map]; rfl
    change _ = proj (A i) ([e i, e i + 1].map c)
    rw [hP, hP]
    congr 1
    have hsub : ([e i, e i + 1].filter P).Sublist l := by
      by_cases h1 : A i (c (e i)) <;> by_cases h2 : A i (c (e i + 1))
      · have := hpair (e i) fun hh => ht i hi (hh ▸ ⟨h1, h2⟩)
        simpa [P, h1, h2] using this
      all_goals simp [P, h1, h2, hmem]
    have hsub' := hsub.filter P
    rw [List.filter_filter] at hsub'
    simp only [Bool.and_self] at hsub'
    refine (hsub'.eq_of_length_le ?_).symm
    refine ((hnd.filter P).subperm fun s hs => ?_).length_le
    rw [List.mem_filter] at hs ⊢
    refine ⟨?_, hs.2⟩
    simpa using he i s (by simpa [P] using hs.2)
  · refine hw.not_transGen hu (c 0, 0) (transGen_of_cycle (n := n) (by omega)
      (f := fun t => (c t, 0)) fun t => ?_)
    obtain ⟨i, h1, h2⟩ := h.linked t
    obtain rfl := hend i t h1 h2
    have hne : c (e i) ≠ c (e i + 1) := fun hh => by
      have : Fact (1 < n) := ⟨by omega⟩
      simpa using h.injective hh
    have hui : u i = [c (e i), c (e i + 1)] := by simp [u, proj, h1, h2]
    exact ⟨i, trivial, [c (e i)], by simp [hui], by simp, by simp [hne], by simp [hui]⟩

theorem locally_common_suffices_iff [Finite ι] {k : ℕ} (hk : 2 ≤ k) :
    (∀ u, Over A u → (∀ S : Finset ι, S.card ≤ k → Common A u S) → Common A u Set.univ) ↔
      ∀ n > k, ¬ ∃ c, Circuit A n c := by
  classical
  constructor
  · rintro h n hn ⟨c, hc⟩
    obtain ⟨u, hu, h1, h2⟩ := hc.counterexample (by omega) hn
    exact h2 (h u hu h1)
  · intro hno u hu hloc
    have ha : PairwiseAgree A u := fun i j => (common_pair_iff hu i j).1 <| by
      simpa using hloc {i, j} (Finset.card_le_two.trans hk)
    by_contra hcom
    obtain ⟨p, hp⟩ : ∃ p, Relation.TransGen (Precedes u) p p := by
      by_contra hcon
      push Not at hcon
      exact hcom ((common_iff hu).2 ⟨ha, hcon⟩)
    obtain ⟨n, hn, f, hf, hshort⟩ := exists_shortest_cycle hp
    have : NeZero n := ⟨hn.ne'⟩
    choose o ho using hf
    have hA : ∀ t, A (o t) (f t).1 := fun t => hu _ _ (mem_of_lt_count (ho t).left)
    have hA' : ∀ t, A (o t) (f (t + 1)).1 := fun t => hu _ _ (mem_of_lt_count (ho t).right)
    have hkn : k < n := by
      by_contra hle
      have hS : (Finset.univ.image o).card ≤ k :=
        Finset.card_image_le.trans (by simpa [ZMod.card] using hle)
      refine (hloc _ hS).not_transGen hu (f 0) (transGen_of_cycle hn fun t => ?_)
      exact ⟨o t, by simp, ho t⟩
    have hcount : ∀ i t, A i (f t).1 → (f t).2 < (u i).count (f t).1 := fun i t hi => by
      have h1 : (proj (A i) (u (o t))).count (f t).1 = (u (o t)).count (f t).1 :=
        List.count_filter (by simpa using hi)
      have h2 : (proj (A (o t)) (u i)).count (f t).1 = (u i).count (f t).1 :=
        List.count_filter (by simpa using hA t)
      rw [← h2, ← ha, h1]
      exact (ho t).left
    have hfar : ∀ i s (j : ℕ), 2 ≤ j → j + 2 ≤ n → A i (f s).1 → ¬ A i (f (s + j)).1 := by
      intro i s j h2 hj h h'
      obtain ⟨hne, h3, h4⟩ := hshort s j h2 hj
      rcases before_or_before (hcount i s h) (hcount i _ h') hne with hb | hb
      · exact h3 ⟨i, hb⟩
      · exact h4 ⟨i, hb⟩
    have hthree : ∀ i s, A i (f s).1 → A i (f (s + 1)).1 → ¬ A i (f (s + 1 + 1)).1 := by
      intro i s h0 h1 h2
      have e2 : s + 1 + 1 = s + ((2 : ℕ) : ZMod n) := by push_cast; ring
      rcases Nat.lt_or_ge n 4 with h | h
      · obtain rfl : n = 3 := by omega
        have hall : ∀ t, A i (f t).1 := fun t => by
          have : t = s ∨ t = s + 1 ∨ t = s + 1 + 1 := by
            clear * -; revert s t; decide
          rcases this with rfl | rfl | rfl <;> assumption
        exact not_transGen_before (transGen_of_cycle hn fun t =>
          before_iff_of_agree hu ha (ho t) (hall t) (hall (t + 1)))
      · exact hfar i s 2 le_rfl h h0 (e2 ▸ h2)
    have hnext : ∀ s, (f s).1 ≠ (f (s + 1)).1 := fun s e =>
      hthree (o (s + 1)) s (e ▸ hA (s + 1)) (hA (s + 1)) (hA' (s + 1))
    refine hno n hkn ⟨fun t => (f t).1, ⟨fun s t e => ?_, fun t => ⟨o t, hA t, hA' t⟩, fun i => ?_⟩⟩
    · change (f s).1 = (f t).1 at e
      rcases around (by omega) s t with h | rfl | rfl | ⟨j, h2, hj, rfl⟩
      · exact h.symm
      · exact absurd e (hnext s)
      · exact absurd e.symm (hnext t)
      · exact absurd (e ▸ hA s) (hfar (o s) s j h2 hj (hA s))
    · by_cases hs : ∃ s, A i (f s).1
      · obtain ⟨s, hs⟩ := hs
        by_cases hs1 : A i (f (s + 1)).1
        · refine ⟨s, fun t ht => ?_⟩
          rcases around (by omega) s t with h | h | rfl | ⟨j, h2, hj, rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hs1 (hthree i t ht hs)
          · exact absurd ht (hfar i s j h2 hj hs)
        · refine ⟨s - 1, fun t ht => ?_⟩
          rcases around (by omega) s t with h | rfl | rfl | ⟨j, h2, hj, rfl⟩
          · exact Or.inr (by simpa using h)
          · exact absurd ht hs1
          · exact Or.inl (by simp)
          · exact absurd ht (hfar i s j h2 hj hs)
      · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hs⟩

theorem pairwise_suffices_iff [Finite ι] :
    (∀ u, Over A u → PairwiseAgree A u → Common A u Set.univ) ↔
      ∀ n ≥ 3, ¬ ∃ c, Circuit A n c := by
  classical
  refine Iff.trans ?_ (locally_common_suffices_iff (A := A) le_rfl)
  refine forall_congr' fun u => forall_congr' fun hu => imp_congr_left ⟨fun ha S hS => ?_, fun h i j => ?_⟩
  · have hpair : ∀ i j, Common A u {i, j} := fun i j => (common_pair_iff hu i j).2 (ha i j)
    obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    · obtain rfl := Finset.card_eq_zero.1 h
      exact ⟨[], by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
      simpa using hpair i i
    · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.1 h
      simpa using hpair i j
  · exact (common_pair_iff hu i j).1 (by simpa using h {i, j} Finset.card_le_two)

namespace Examples.ThreeRecords

/-- Of three kinds, observer `i` watches the two other than `i`. -/
def Watches (i x : Fin 3) : Prop := x ≠ i

instance (i : Fin 3) : DecidablePred (Watches i) := fun x => inferInstanceAs (Decidable (x ≠ i))

/-- `1` before `2`, `2` before `0`, `0` before `1`. -/
def record : Fin 3 → List (Fin 3) := ![[1, 2], [2, 0], [0, 1]]

theorem agree_no_common : Over Watches record ∧ PairwiseAgree Watches record ∧ ¬ Common Watches record Set.univ := by
  have hu : Over Watches record := by unfold Over Watches record; decide
  refine ⟨hu, by unfold PairwiseAgree; decide, fun h => ?_⟩
  have h0 : Before (record 0) (1, 0) (2, 0) := ⟨[1], by decide⟩
  have h1 : Before (record 1) (2, 0) (0, 0) := ⟨[2], by decide⟩
  have h2 : Before (record 2) (0, 0) (1, 0) := ⟨[0], by decide⟩
  exact h.not_transGen hu (1, 0)
    (((Relation.TransGen.single ⟨0, trivial, h0⟩).tail ⟨1, trivial, h1⟩).tail ⟨2, trivial, h2⟩)

end Examples.ThreeRecords

namespace Examples.FourRecords

/-- Of four kinds, observer `i` watches the three other than `i`. -/
def Watches (i x : Fin 4) : Prop := x ≠ i

instance (i : Fin 4) : DecidablePred (Watches i) := fun x => inferInstanceAs (Decidable (x ≠ i))

theorem pairwise_suffices (u : Fin 4 → List (Fin 4)) (hu : Over Watches u) (ha : PairwiseAgree Watches u) :
    Common Watches u Set.univ := by
  refine pairwise_suffices_iff.2 ?_ u hu ha
  rintro n hn ⟨c, hc⟩
  have : NeZero n := ⟨by omega⟩
  have hcard : n ≤ 4 := by simpa [ZMod.card] using Fintype.card_le_of_injective c hc.injective
  have hsurj : ∀ i, ∃ t, c t = i := fun i => by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := hc.narrow i
    have : (Finset.univ : Finset (ZMod n)) ⊆ {e, e + 1} := fun t _ => by
      simpa using he t (hcon t)
    have := (Finset.card_le_card this).trans Finset.card_le_two
    simp only [Finset.card_univ, ZMod.card] at this
    omega
  obtain rfl : n = 4 := by
    have := Fintype.card_le_of_surjective c hsurj
    simp only [Fintype.card_fin, ZMod.card] at this
    omega
  obtain ⟨e, he⟩ := hc.narrow (c 0)
  have h1 := he 1 (fun h => absurd (hc.injective h) (by decide))
  have h2 := he 2 (fun h => absurd (hc.injective h) (by decide))
  have h3 := he 3 (fun h => absurd (hc.injective h) (by decide))
  revert h1 h2 h3
  clear * -
  revert e
  decide

/-- Orders each observer may have recorded, each kind occurring once.  Observer `3` does not know which way
round `0, 1, 2` came, nor observer `0` which way round `1, 2, 3`; observer `2` knows that `1` came first or
last of `0, 1, 3`; observer `1` knows nothing. -/
def possible : Fin 4 → List (List (Fin 4)) :=
  ![[[1, 2, 3], [3, 2, 1]],
    [[0, 2, 3], [0, 3, 2], [2, 0, 3], [2, 3, 0], [3, 0, 2], [3, 2, 0]],
    [[0, 3, 1], [3, 0, 1], [1, 0, 3], [1, 3, 0]],
    [[0, 1, 2], [2, 1, 0]]]

theorem possible_pairwise_not_common :
    PossiblePairwise Watches (fun i => {u | u ∈ possible i}) ∧
      ¬ ∃ w, ∀ i, proj (Watches i) w ∈ possible i := by
  refine ⟨by unfold PossiblePairwise; simp only [Set.mem_ofPred_eq]; decide, ?_⟩
  rintro ⟨w, hw⟩
  have key : ∀ i v x y, proj (Watches i) w = v → Watches i x → Watches i y → Before v (x, 0) (y, 0) →
      Before w (x, 0) (y, 0) := fun i v x y h hx hy hb => (before_proj hx hy).1 (h ▸ hb)
  have asymm : ∀ {x y : Fin 4}, Before w (x, 0) (y, 0) → ¬ Before w (y, 0) (x, 0) :=
    fun h h' => not_before_self (h.trans h')
  have h3 : (Before w (0, 0) (1, 0) ∧ Before w (1, 0) (2, 0)) ∨
      (Before w (2, 0) (1, 0) ∧ Before w (1, 0) (0, 0)) := by
    have := hw 3
    simp only [possible, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact Or.inl ⟨key 3 _ 0 1 h (by decide) (by decide) ⟨[0], by decide⟩,
        key 3 _ 1 2 h (by decide) (by decide) ⟨[0, 1], by decide⟩⟩
    · exact Or.inr ⟨key 3 _ 2 1 h (by decide) (by decide) ⟨[2], by decide⟩,
        key 3 _ 1 0 h (by decide) (by decide) ⟨[2, 1], by decide⟩⟩
  have h0 : (Before w (1, 0) (2, 0) ∧ Before w (1, 0) (3, 0)) ∨
      (Before w (2, 0) (1, 0) ∧ Before w (3, 0) (1, 0)) := by
    have := hw 0
    simp only [possible, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact Or.inl ⟨key 0 _ 1 2 h (by decide) (by decide) ⟨[1], by decide⟩,
        key 0 _ 1 3 h (by decide) (by decide) ⟨[1], by decide⟩⟩
    · exact Or.inr ⟨key 0 _ 2 1 h (by decide) (by decide) ⟨[3, 2], by decide⟩,
        key 0 _ 3 1 h (by decide) (by decide) ⟨[3], by decide⟩⟩
  have h2 : (Before w (0, 0) (1, 0) ∧ Before w (3, 0) (1, 0)) ∨
      (Before w (1, 0) (0, 0) ∧ Before w (1, 0) (3, 0)) := by
    have := hw 2
    simp only [possible, Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h
    · exact Or.inl ⟨key 2 _ 0 1 h (by decide) (by decide) ⟨[0], by decide⟩,
        key 2 _ 3 1 h (by decide) (by decide) ⟨[0, 3], by decide⟩⟩
    · exact Or.inl ⟨key 2 _ 0 1 h (by decide) (by decide) ⟨[3, 0], by decide⟩,
        key 2 _ 3 1 h (by decide) (by decide) ⟨[3], by decide⟩⟩
    · exact Or.inr ⟨key 2 _ 1 0 h (by decide) (by decide) ⟨[1], by decide⟩,
        key 2 _ 1 3 h (by decide) (by decide) ⟨[1], by decide⟩⟩
    · exact Or.inr ⟨key 2 _ 1 0 h (by decide) (by decide) ⟨[1], by decide⟩,
        key 2 _ 1 3 h (by decide) (by decide) ⟨[1], by decide⟩⟩
  rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h0 with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases h2 with ⟨e, f⟩ | ⟨e, f⟩ <;>
    first
      | exact asymm a c | exact asymm b c | exact asymm a e | exact asymm b e | exact asymm d f

end Examples.FourRecords

/-- Which covers let possible records be combined pair by pair: an ordering in which each observer meets the
earlier ones inside what a single earlier one watches would be the criterion. -/
def possibleRecordsCombine : Cascade.Wanted where
  statement := ∀ (L : Type) (n : ℕ) (A : Fin n → L → Prop) [∀ i, DecidablePred (A i)],
    (∀ R : Fin n → Set (List L), (∀ i, ∀ u ∈ R i, ∀ x ∈ u, A i x) → PossiblePairwise A R →
      ∀ i, ∀ u ∈ R i, ∃ w, proj (A i) w = u ∧ ∀ j, proj (A j) w ∈ R j) ↔
    ∃ σ : Equiv.Perm (Fin n), Form.Glue.Windows.JoinDependency.RunningIntersection fun i => {x | A (σ i) x}

end Cascade.Histories.JointReturns.CommonHistory
