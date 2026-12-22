import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# When the possible records of several observers combine

Of each of finitely many observers we know only a set `R i` of records they may have made.  Suppose every
possible record of one observer agrees, on what both watch, with some possible record of any other
(`PossiblePairwise`).  Does every possible record belong to one history compatible with everybody
(`PossibleCombine`)?

**`possiblePairsSuffice_iff`.**  This holds for all such `R` exactly when the observers can be ordered so that
each shares with the earlier ones only kinds watched by a single earlier one: running intersection
(`Form.Glue.Windows.JoinDependency.RunningIntersection`).

* *Enough*: add the observers one at a time; each step is the two-observer merge `exists_merge_iff`.
* *Needed* (`exists_ear`): let the possible records of `i` be the nodes, of the tree of all finite sequences
  of observers, that end in `i`.  The record at a node shows each kind repeated a number of times that codes
  the place where that kind entered the branch.  Adjoining `j` to a branch shows pairwise agreement.  One
  history compatible with everybody selects a node for each observer, and the parent of a deepest selected
  node watches everything its observer shares with the others.

Necessity is proved with infinite sets of possible records; whether the condition is still needed when every
`R i` is finite is not proved here.

This asks more of the observers than `pairwise_suffices_iff`, where each record is known
(`PossiblePairsSuffice.known`): `Examples.FourRecords` satisfies that criterion and fails this one, with two possible records each.  With
three observers the two agree (`Examples.possiblePairsSuffice_three`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.PossibleRecords

open CommonHistory OrderedCuts
open Form.Glue.Windows.JoinDependency (RunningIntersection)

variable {L ι : Type}

/-- `R i` consists of records observer `i` can make: they contain only kinds it watches. -/
def PossibleWithin (A : ι → L → Prop) (R : ι → Set (List L)) : Prop :=
  ∀ i, ∀ u ∈ R i, ∀ x ∈ u, A i x

/-- Every possible record of one observer agrees, on what both watch, with some possible record of
any other. -/
def PossiblePairwise (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (R : ι → Set (List L)) : Prop :=
  ∀ i j, ∀ u ∈ R i, ∃ v ∈ R j, proj (A j) u = proj (A i) v

/-- Every possible record of any observer belongs to a history all the observers could have
recorded. -/
def PossibleCombine (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (R : ι → Set (List L)) : Prop :=
  ∀ i, ∀ u ∈ R i, ∃ w, proj (A i) w = u ∧ ∀ j, proj (A j) w ∈ R j

/-- The covers for which pairwise agreement always suffices. -/
def PossiblePairsSuffice (A : ι → L → Prop) [∀ i, DecidablePred (A i)] : Prop :=
  ∀ R, PossibleWithin A R → PossiblePairwise A R → PossibleCombine A R

/-- The kinds each observer watches, as sets. -/
abbrev watched (A : ι → L → Prop) (i : ι) : Set L := {x | A i x}

/-! ## The condition is enough -/

section Enough

/-- One more observer `e`, sharing with those of `S` only kinds that `k ∈ S` watches, can be merged
into a history of `S` as soon as their record agrees with that of `k`. -/
theorem exists_extend {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {e k : ι} {S : Set ι}
    (hk : k ∈ S) (hear : ∀ j ∈ S, ∀ x, A e x → A j x → A k x) {w t : List L}
    (hw : ∀ x ∈ w, ∃ j ∈ S, A j x) (ht : ∀ x ∈ t, A e x)
    (h : proj (A e) (proj (A k) w) = proj (A k) t) :
    ∃ w', (∀ x ∈ w', A e x ∨ ∃ j ∈ S, A j x) ∧ proj (A e) w' = t ∧
      ∀ j ∈ S, proj (A j) w' = proj (A j) w := by
  classical
  let U : L → Prop := fun x => ∃ j ∈ S, A j x
  have agree : proj (A e) w = proj U t := by
    rw [proj_congr U (A k) fun x hx =>
      ⟨fun ⟨j, hj, hx'⟩ => hear j hj x (ht x hx) hx', fun hx' => ⟨k, hk, hx'⟩⟩, ← h]
    refine (proj_proj_of_imp _ _ fun x hx he => ?_).symm
    obtain ⟨j, hj, hx'⟩ := hw x hx
    exact hear j hj x he hx'
  obtain ⟨m, hmU, hme⟩ := (exists_merge_iff U (A e) w t hw ht).2 agree
  let V : L → Prop := fun x => A e x ∨ U x
  refine ⟨proj V m, fun x hx => ((mem_proj _).1 hx).2, ?_, fun j hj => ?_⟩
  · rw [proj_proj_of_imp _ _ fun x _ hx => Or.inl hx, hme]
  · rw [proj_proj_of_imp _ _ fun x _ hx => Or.inr ⟨j, hj, hx⟩, ← hmU,
      proj_proj_of_imp _ _ fun x _ hx => ⟨j, hj, hx⟩]

/-- Along a running intersection, every possible record of an observer before `k` extends to a
history of all the observers before `k`. -/
theorem exists_history_before {n : ℕ} {A : Fin n → L → Prop} [∀ i, DecidablePred (A i)]
    {R : Fin n → Set (List L)} (hA : RunningIntersection (watched A)) (hR : PossibleWithin A R)
    (hp : PossiblePairwise A R) : ∀ k ≤ n, ∀ i : Fin n, i.val < k → ∀ u ∈ R i,
      ∃ w, (∀ x ∈ w, ∃ j ∈ {j : Fin n | j.val < k}, A j x) ∧ proj (A i) w = u ∧
        ∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w ∈ R j := by
  intro k
  induction k with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro hkn i hi u hu
    let K : Fin n := ⟨k, hkn⟩
    have split : ∀ j : Fin n, j.val < k + 1 → j = K ∨ j.val < k := fun j hj =>
      (Nat.lt_succ_iff_lt_or_eq.1 hj).symm.imp_left Fin.ext
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have only : ∀ j : Fin n, j.val < k + 1 → j = i := fun j hj => Fin.ext (by omega)
      have hw := proj_of_all (A i) (hR i u hu)
      exact ⟨u, fun x hx => ⟨i, hi, hR i u hu x hx⟩, hw, fun j hj => by
        rw [only j hj, hw]; exact hu⟩
    obtain ⟨m, hm, hmem⟩ := hA K hk0
    have hear : ∀ j ∈ {j : Fin n | j.val < k}, ∀ x, A K x → A j x → A m x :=
      fun j hj x hx hjx => hmem x hx ⟨j, hj, hjx⟩
    -- merge a record of `K` into a history of the earlier observers
    have finish : ∀ w, (∀ x ∈ w, ∃ j ∈ {j : Fin n | j.val < k}, A j x) →
        (∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w ∈ R j) → ∀ t ∈ R K,
        proj (A K) (proj (A m) w) = proj (A m) t →
        ∃ w', (∀ x ∈ w', ∃ j ∈ {j : Fin n | j.val < k + 1}, A j x) ∧ proj (A K) w' = t ∧
          (∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w' = proj (A j) w) ∧
          ∀ j ∈ {j : Fin n | j.val < k + 1}, proj (A j) w' ∈ R j := by
      intro w hwl hwR t ht h
      obtain ⟨w', h1, h2, h3⟩ := exists_extend hm hear hwl (hR K t ht) h
      refine ⟨w', fun x hx => ?_, h2, h3, fun j hj => ?_⟩
      · rcases h1 x hx with hx | ⟨j, hj, hx⟩
        · exact ⟨K, Nat.lt_succ_self k, hx⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      · rcases split j hj with rfl | hj
        · rwa [h2]
        · rw [h3 j hj]; exact hwR j hj
    rcases split i hi with rfl | hi
    · obtain ⟨v, hv, huv⟩ := hp K m u hu
      obtain ⟨w, hwl, hwm, hwR⟩ := ih (Nat.le_of_succ_le hkn) m hm v hv
      obtain ⟨w', h1, h2, -, h4⟩ := finish w hwl hwR u hu (by rw [hwm, huv])
      exact ⟨w', h1, h2, h4⟩
    · obtain ⟨w, hwl, hwi, hwR⟩ := ih (Nat.le_of_succ_le hkn) i hi u hu
      obtain ⟨t, ht, hmt⟩ := hp m K _ (hwR m hm)
      obtain ⟨w', h1, -, h3, h4⟩ := finish w hwl hwR t ht hmt
      exact ⟨w', h1, (h3 i hi).trans hwi, h4⟩

/-- **Enough.**  If the observers can be ordered with running intersection, pairwise agreement
suffices. -/
theorem possiblePairsSuffice_of_runningIntersection {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {n : ℕ}
    (σ : Fin n ≃ ι) (hA : RunningIntersection fun k => watched A (σ k)) : PossiblePairsSuffice A := by
  intro R hR hp i u hu
  obtain ⟨k, rfl⟩ := σ.surjective i
  obtain ⟨w, -, h1, h2⟩ := exists_history_before (A := fun k => A (σ k)) (R := fun k => R (σ k))
    hA (fun k => hR (σ k)) (fun a b => hp (σ a) (σ b)) n le_rfl k k.isLt u hu
  refine ⟨w, h1, fun j => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective j
  exact h2 j j.isLt

end Enough

/-! ## The tree of branches

A branch is a list of observers, the latest first. -/

section Tree

variable (A : ι → L → Prop) [∀ i, DecidablePred (A i)]

/-- Where the kind `x` entered the branch: the longest end segment whose first observer was not
preceded by one watching `x`. -/
def entry : List ι → L → List ι
  | [], _ => []
  | [i], _ => [i]
  | i :: k :: r, x => if A k x then entry (k :: r) x else i :: k :: r

theorem entry_suffix (x : L) : ∀ p : List ι, entry A p x <:+ p
  | [] => List.suffix_rfl
  | [_] => List.suffix_rfl
  | i :: k :: r => by
    rw [entry]
    split
    · exact (entry_suffix x (k :: r)).trans (List.suffix_cons _ _)
    · exact List.suffix_rfl

/-- Repeating the latest observer changes nothing, so a branch can be taken without such a
repetition. -/
theorem exists_unrepeated (i : ι) : ∀ r : List ι, ∃ r', r' ⊆ r ∧ (∀ k t, r' = k :: t → k ≠ i) ∧
    ∀ x, A i x → entry A (i :: r') x = entry A (i :: r) x
  | [] => ⟨[], List.Subset.refl _, by simp, fun _ _ => rfl⟩
  | k :: r => by
    by_cases hk : k = i
    · subst hk
      obtain ⟨r', h1, h2, h3⟩ := exists_unrepeated k r
      exact ⟨r', fun y hy => List.mem_cons_of_mem _ (h1 hy), h2,
        fun x hx => by rw [h3 x hx, entry, ite_eq_left hx]⟩
    · exact ⟨k :: r, List.Subset.refl _, fun _ _ h => (List.cons.inj h).1 ▸ hk, fun _ _ => rfl⟩

/-- The word showing each kind `x` of `V` repeated `f x` times. -/
def tally (V : List L) (f : L → ℕ) : List L := V.flatMap fun x => List.replicate (f x) x

theorem proj_tally_congr {P : L → Prop} [DecidablePred P] {V : List L} {f g : L → ℕ}
    (h : ∀ x, P x → f x = g x) : proj P (tally V f) = proj P (tally V g) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    simp only [tally, List.flatMap_cons, proj_append] at ih ⊢
    rw [ih]
    by_cases ha : P a
    · rw [h a ha]
    · simp [proj, ha]

theorem count_tally [DecidableEq L] {V : List L} (hV : V.Nodup) (f : L → ℕ) {x : L} (hx : x ∈ V) :
    (tally V f).count x = f x := by
  induction V with
  | nil => simp at hx
  | cons a V ih =>
    obtain ⟨ha, hV⟩ := List.nodup_cons.1 hV
    simp only [tally, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · have : (V.flatMap fun x => List.replicate (f x) x).count x = 0 := by
        refine List.count_eq_zero.2 fun h => ?_
        obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 h
        exact ha (List.eq_of_mem_replicate hxy ▸ hy)
      simp [this]
    · have : a ≠ x := fun h => ha (h ▸ hx)
      simp [ih hV hx, this]

variable [Encodable ι]

/-- The history shown at a branch: every kind of `V`, repeated so as to code where it entered. -/
def shown (V : List L) (p : List ι) : List L := tally V fun x => Encodable.encode (entry A p x)

/-- The possible records of `i`: what `i` sees of the branches through `s` that end in `i`. -/
def branchRecords (s : Set ι) (V : List L) (i : ι) : Set (List L) :=
  {u | ∃ r : List ι, (∀ k ∈ r, k ∈ s) ∧ u = proj (A i) (shown A V (i :: r))}

theorem branchRecords_records (s : Set ι) (V : List L) : PossibleWithin A (branchRecords A s V) := by
  rintro i _ ⟨r, -, rfl⟩ x hx
  exact ((mem_proj _).1 hx).2

/-- Adjoining `j` to a branch ending in `i` keeps what both watch. -/
theorem branchRecords_agree (s : Set ι) (V : List L) {i : ι} (hi : i ∈ s) (j : ι) {u : List L}
    (hu : u ∈ branchRecords A s V i) :
    ∃ v ∈ branchRecords A s V j, proj (A j) u = proj (A i) v := by
  obtain ⟨r, hr, rfl⟩ := hu
  refine ⟨_, ⟨i :: r, by simpa using ⟨hi, hr⟩, rfl⟩, ?_⟩
  rw [proj_proj (A j) (A i)]
  exact congrArg _ (proj_tally_congr fun x hx => by rw [entry, ite_eq_left hx])

end Tree

/-! ## The condition is needed -/

section Needed

variable (A : ι → L → Prop) [∀ i, DecidablePred (A i)]

/-- Among the observers of `s`, nonempty pairwise agreeing sets of possible records always leave some
history compatible with everybody. -/
def SomeHistory (s : Finset ι) : Prop :=
  ∀ R : ι → Set (List L), PossibleWithin A R →
    (∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ R i, ∃ v ∈ R j, proj (A j) u = proj (A i) v) →
    (∀ i ∈ s, (R i).Nonempty) → ∃ w, ∀ j ∈ s, proj (A j) w ∈ R j

variable {A}

/-- Finitely many kinds already decide every inclusion `A i ∩ A j ⊆ A k`. -/
theorem exists_test_kinds [Finite ι] (A : ι → L → Prop) : ∃ V : List L, V.Nodup ∧
    ∀ i j k, (∀ x ∈ V, A i x → A j x → A k x) → ∀ x, A i x → A j x → A k x := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ t : ι × ι × ι, ∃ F : Finset L, (∀ x ∈ F, A t.1 x → A t.2.1 x → A t.2.2 x) →
      ∀ x, A t.1 x → A t.2.1 x → A t.2.2 x := fun t => by
    by_cases ht : ∀ x, A t.1 x → A t.2.1 x → A t.2.2 x
    · exact ⟨∅, fun _ => ht⟩
    · push Not at ht
      obtain ⟨x, h1, h2, h3⟩ := ht
      exact ⟨{x}, fun h => absurd (h x (Finset.mem_singleton_self x) h1 h2) h3⟩
  choose F hF using h
  refine ⟨(Finset.univ.biUnion F).toList, Finset.nodup_toList _, fun i j k h => hF (i, j, k) ?_⟩
  exact fun x hx => h x (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩))

/-- **An observer who can be added last.**  If pairwise agreement always leaves a compatible history,
some observer `i` shares with the others only kinds watched by a single other observer `k`. -/
theorem exists_ear [Finite ι] {s : Finset ι} (hs : s.Nontrivial) (h : SomeHistory A s) :
    ∃ i ∈ s, ∃ k ∈ s, k ≠ i ∧ ∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.toEncodable ι
  obtain ⟨V, hV, htest⟩ := exists_test_kinds A
  obtain ⟨w, hw⟩ := h (branchRecords A s V) (branchRecords_records A s V)
    (fun i hi j _ u hu => branchRecords_agree A s V hi j hu)
    (fun i _ => ⟨_, [], by simp, rfl⟩)
  -- the branch selected for each observer, without repetition of its latest observer
  have hsel : ∀ j : ι, ∃ r : List ι, j ∈ s → (∀ k ∈ r, k ∈ s) ∧ (∀ k t, r = k :: t → k ≠ j) ∧
      ∀ x ∈ V, A j x → w.count x = Encodable.encode (entry A (j :: r) x) := fun j => by
    by_cases hj : j ∈ s
    · obtain ⟨r, hr, hjr⟩ := hw j hj
      obtain ⟨r', h1, h2, h3⟩ := exists_unrepeated A j r
      refine ⟨r', fun _ => ⟨fun k hk => hr k (h1 hk), h2, fun x hx hjx => ?_⟩⟩
      have hc := congrArg (List.count x) hjr
      rw [count_proj _ hjx, count_proj _ hjx, shown, count_tally hV _ hx] at hc
      rw [hc, h3 x hjx]
    · exact ⟨[], fun h => absurd h hj⟩
  choose r hr using hsel
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => (r j).length) hs.nonempty
  -- a shared kind cannot have entered at the deepest selected node itself
  have key : ∀ j ∈ s, j ≠ i → ∀ x ∈ V, A i x → A j x → entry A (i :: r i) x ≠ i :: r i := by
    intro j hj hji x hx hix hjx he
    have e : entry A (i :: r i) x = entry A (j :: r j) x := Encodable.encode_injective
      (((hr i hi).2.2 x hx hix).symm.trans ((hr j hj).2.2 x hx hjx))
    have hsuf : i :: r i <:+ j :: r j := by
      rw [← he, e]; exact entry_suffix A x _
    have := hsuf.eq_of_length_le (by simpa using hmax j hj)
    exact hji (List.cons.inj this).1.symm
  refine ⟨i, hi, ?_⟩
  cases hri : r i with
  | nil =>
    obtain ⟨k, hk, hki⟩ := hs.exists_ne i
    refine ⟨k, hk, hki, fun j hj hji => htest i j k fun x hx hix hjx => ?_⟩
    exact absurd (by rw [hri]; rfl) (key j hj hji x hx hix hjx)
  | cons k t =>
    refine ⟨k, (hr i hi).1 k (by simp [hri]), (hr i hi).2.1 k t hri,
      fun j hj hji => htest i j k fun x hx hix hjx => ?_⟩
    by_contra hkx
    exact key j hj hji x hx hix hjx (by rw [hri, entry, ite_eq_right hkx])

/-- Leaving out such an observer keeps the property: give them what `k`'s records determine. -/
theorem SomeHistory.erase [DecidableEq ι] {s : Finset ι} (h : SomeHistory A s) {i k : ι}
    (hk : k ∈ s) (hki : k ≠ i) (hear : ∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x) :
    SomeHistory A (s.erase i) := by
  intro R hR hp hne
  have hk' : k ∈ s.erase i := Finset.mem_erase.2 ⟨hki, hk⟩
  let R' : ι → Set (List L) := fun j => if j = i then proj (A i) '' R k else R j
  have hi' : R' i = proj (A i) '' R k := ite_eq_left rfl
  have hj' : ∀ j, j ≠ i → R' j = R j := fun j hj => ite_eq_right hj
  -- what a record of `k` and a record of `j` agreeing with it show to `i`
  have through : ∀ j ∈ s, j ≠ i → ∀ v ∈ R k, ∀ t ∈ R j, proj (A j) v = proj (A k) t →
      proj (A j) (proj (A i) v) = proj (A i) t := by
    intro j hj hji v _ t ht hvt
    rw [proj_proj, hvt]
    exact proj_proj_of_imp _ _ fun x hx hix => hear j hj hji x hix (hR j t ht x hx)
  obtain ⟨w, hw⟩ := h R'
    (fun j u hu => by
      by_cases hj : j = i
      · subst hj; rw [hi'] at hu
        obtain ⟨v, -, rfl⟩ := hu
        exact fun x hx => ((mem_proj _).1 hx).2
      · rw [hj' j hj] at hu; exact hR j u hu)
    (fun a ha b hb u hu => by
      by_cases hai : a = i <;> by_cases hbi : b = i
      · subst hai; subst hbi; exact ⟨u, hu, rfl⟩
      · subst hai; rw [hi'] at hu; rw [hj' b hbi]
        obtain ⟨v, hv, rfl⟩ := hu
        obtain ⟨t, ht, hvt⟩ := hp k hk' b (Finset.mem_erase.2 ⟨hbi, hb⟩) v hv
        exact ⟨t, ht, through b hb hbi v hv t ht hvt⟩
      · subst hbi; rw [hj' a hai] at hu; rw [hi']
        obtain ⟨v, hv, huv⟩ := hp a (Finset.mem_erase.2 ⟨hai, ha⟩) k hk' u hu
        exact ⟨_, ⟨v, hv, rfl⟩, (through a ha hai v hv u hu huv.symm).symm⟩
      · rw [hj' a hai] at hu; rw [hj' b hbi]
        exact hp a (Finset.mem_erase.2 ⟨hai, ha⟩) b (Finset.mem_erase.2 ⟨hbi, hb⟩) u hu)
    (fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [hi']; exact (hne k hk').image _
      · rw [hj' j hji]; exact hne j (Finset.mem_erase.2 ⟨hji, hj⟩))
  refine ⟨w, fun j hj => ?_⟩
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  exact hj' j hji ▸ hw j hj

/-- An observer sharing with the earlier ones only what one of them watches can be put last. -/
theorem runningIntersection_snoc {n : ℕ} {U : Fin (n + 1) → Set L}
    (h : RunningIntersection fun k : Fin n => U k.castSucc) {m : Fin n}
    (hm : ∀ j : Fin n, ∀ x ∈ U (Fin.last n), x ∈ U j.castSucc → x ∈ U m.castSucc) :
    RunningIntersection U := by
  intro k hk
  induction k using Fin.lastCases with
  | last =>
    refine ⟨m.castSucc, m.isLt, fun x hx ⟨j, hj, hjx⟩ => ?_⟩
    exact hm ⟨j.val, hj⟩ x hx hjx
  | cast k =>
    obtain ⟨m', hm', hmem⟩ := h k hk
    refine ⟨m'.castSucc, hm', fun x hx ⟨j, hj, hjx⟩ => hmem x hx ⟨⟨j.val, ?_⟩, hj, hjx⟩⟩
    exact lt_trans hj k.isLt

/-- **Needed.**  If pairwise agreement always leaves a compatible history, the observers can be
ordered with running intersection. -/
theorem SomeHistory.exists_runningIntersection [Finite ι] {s : Finset ι} (h : SomeHistory A s) :
    ∃ (n : ℕ) (e : Fin n → ι), Function.Injective e ∧ (∀ i, i ∈ s ↔ ∃ k, e k = i) ∧
      RunningIntersection fun k => watched A (e k) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Fin.elim0, fun a => a.elim0, by simp, fun k => k.elim0⟩
    rcases hne.exists_eq_singleton_or_nontrivial with ⟨i, rfl⟩ | hs
    · exact ⟨1, fun _ => i, fun _ _ _ => Subsingleton.elim _ _, by simp [eq_comm],
        fun k hk => absurd k.isLt (by omega)⟩
    obtain ⟨i, hi, k, hk, hki, hear⟩ := exists_ear hs h
    obtain ⟨n, e, he, hes, hrun⟩ := ih _ (Finset.erase_ssubset hi) (h.erase hk hki hear)
    have hmem : ∀ a, e a ∈ s ∧ e a ≠ i := fun a =>
      (Finset.mem_erase.1 ((hes _).2 ⟨a, rfl⟩)).symm
    obtain ⟨m, rfl⟩ := (hes k).1 (Finset.mem_erase.2 ⟨hki, hk⟩)
    refine ⟨n + 1, Fin.snoc e i, Fin.snoc_injective_iff.2 ⟨he, fun ⟨a, ha⟩ => (hmem a).2 ha⟩,
      fun j => ?_, runningIntersection_snoc (m := m) (by simpa using hrun) ?_⟩
    · rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hes, Finset.mem_erase]
      by_cases hji : j = i
      · simp [hji, hi]
      · simp [hji, Ne.symm hji]
    · intro j x hx hjx
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx hjx ⊢
      exact hear (e j) (hmem j).1 (hmem j).2 x hx hjx

end Needed

/-! ## The characterization -/

section Characterization

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

theorem PossiblePairsSuffice.someHistory [Fintype ι] (h : PossiblePairsSuffice A) :
    SomeHistory A Finset.univ := by
  intro R hR hp hne
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨[], fun j => isEmptyElim j⟩
  · obtain ⟨u, hu⟩ := hne i (Finset.mem_univ i)
    obtain ⟨w, -, hw⟩ := h R hR (fun a b => hp a (Finset.mem_univ a) b (Finset.mem_univ b)) i u hu
    exact ⟨w, fun j _ => hw j⟩

theorem SomeHistory.exists_order [Fintype ι] (h : SomeHistory A Finset.univ) :
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k) := by
  obtain ⟨n, e, he, hes, hrun⟩ := h.exists_runningIntersection
  exact ⟨n, Equiv.ofBijective e ⟨he, fun i => (hes i).1 (Finset.mem_univ i)⟩, hrun⟩

/-- **When pairwise agreement of possible records is enough.**  It always suffices exactly when the
observers can be ordered so that each shares with the earlier ones only kinds watched by a single
earlier one. -/
theorem possiblePairsSuffice_iff_exists_order [Finite ι] :
    PossiblePairsSuffice A ↔ ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k) := by
  have := Fintype.ofFinite ι
  exact ⟨fun h => h.someHistory.exists_order,
    fun ⟨_, σ, hσ⟩ => possiblePairsSuffice_of_runningIntersection σ hσ⟩

/-- `possiblePairsSuffice_iff_exists_order` for observers `0, …, n - 1`: some reordering has running
intersection. -/
theorem possiblePairsSuffice_iff {n : ℕ} {A : Fin n → L → Prop} [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A ↔ ∃ σ : Fin n ≃ Fin n, RunningIntersection fun k => watched A (σ k) := by
  refine possiblePairsSuffice_iff_exists_order.trans ⟨?_, fun ⟨σ, hσ⟩ => ⟨n, σ, hσ⟩⟩
  rintro ⟨m, σ, hσ⟩
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact ⟨σ, hσ⟩

/-- **Failure is total.**  When pairwise agreement does not always suffice, some nonempty, pairwise
agreeing sets of possible records admit no compatible history at all. -/
theorem exists_no_history [Finite ι] (h : ¬ PossiblePairsSuffice A) :
    ∃ R, PossibleWithin A R ∧ PossiblePairwise A R ∧ (∀ i, (R i).Nonempty) ∧
      ¬ ∃ w, ∀ j, proj (A j) w ∈ R j := by
  have := Fintype.ofFinite ι
  by_contra hno
  push Not at hno
  refine h (possiblePairsSuffice_iff_exists_order.2 (SomeHistory.exists_order fun R hR hp hne => ?_))
  obtain ⟨w, hw⟩ := hno R hR (fun a b => hp a (Finset.mem_univ a) b (Finset.mem_univ b))
    fun i => hne i (Finset.mem_univ i)
  exact ⟨w, fun j _ => hw j⟩

/-- If one observer watches every kind that two others share, pairwise agreement suffices. -/
theorem possiblePairsSuffice_of_hub [Finite ι] (k : ι)
    (hk : ∀ i j, i ≠ j → ∀ x, A i x → A j x → A k x) : PossiblePairsSuffice A := by
  classical
  have := Fintype.ofFinite ι
  let σ := (Fintype.equivFin ι).symm
  have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨k⟩
  -- put `k` first, in any order
  refine possiblePairsSuffice_of_runningIntersection
    ((Equiv.swap ⟨0, h0⟩ (σ.symm k)).trans σ) fun a ha => ⟨⟨0, h0⟩, ha, ?_⟩
  rintro x hx ⟨j, hj, hjx⟩
  have := hk _ _ (fun e => hj.ne' (congrArg Fin.val (Equiv.injective _ e))) x hx hjx
  simpa using this

/-- If possible records that agree in pairs always combine, then known records that agree in pairs always
have a common history. -/
theorem PossiblePairsSuffice.known (h : PossiblePairsSuffice A) :
    ∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ := by
  intro u hu ha
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨[], fun j => isEmptyElim j⟩
  · obtain ⟨w, -, hw⟩ := h (fun i => {u i}) (by rintro i _ rfl; exact hu i)
      (by rintro i j _ rfl; exact ⟨_, rfl, ha i j⟩) i _ rfl
    exact ⟨w, fun j _ => hw j⟩

end Characterization

/-! ## Small arrangements -/

namespace Examples

/-- No observers: nothing to combine. -/
theorem possiblePairsSuffice_of_isEmpty [IsEmpty ι] (A : ι → L → Prop) [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A := fun _ _ _ i => isEmptyElim i

/-- Two observers always suffice, whatever they watch. -/
theorem possiblePairsSuffice_two (A : Fin 2 → L → Prop) [∀ i, DecidablePred (A i)] : PossiblePairsSuffice A :=
  possiblePairsSuffice_of_hub 0 fun i j hij x hi hj => by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Observers who watch nothing in common always suffice; observers watching nothing are a case. -/
theorem possiblePairsSuffice_of_disjoint [Finite ι] (A : ι → L → Prop) [∀ i, DecidablePred (A i)]
    (h : ∀ i j, i ≠ j → ∀ x, A i x → ¬ A j x) : PossiblePairsSuffice A := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨k⟩⟩
  · exact possiblePairsSuffice_of_isEmpty A
  · exact possiblePairsSuffice_of_hub k fun i j hij x hi hj => absurd hj (h i j hij x hi)

/-- `n ≥ 3` observers, each missing one kind of their own among `n`: pairwise agreement does not
suffice.  For `n = 3` this is the triangle; for `n ≥ 4` any two kinds are watched together, so the
failure is not one of a cycle of kinds. -/
theorem not_possiblePairsSuffice_missing_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ PossiblePairsSuffice (fun i x : Fin n => x ≠ i) := by
  intro h
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i, -, k, -, hki, hear⟩ := exists_ear Finset.univ_nontrivial h.someHistory
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ ({i, k} : Finset (Fin n)) := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun x _ => hall x : Finset.univ ⊆ ({i, k} : Finset (Fin n)))
    have h2 := Finset.card_le_two (a := i) (b := k)
    simp at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact hear j (Finset.mem_univ j) hj.1 k hki (Ne.symm hj.2) rfl

/-- **Adding an observer can repair the failure.**  The triangle fails
(`not_possiblePairsSuffice_missing_one`); with a fourth observer watching everything it suffices.  So the
property does not pass to a subset of the observers. -/
theorem possiblePairsSuffice_triangle_with_witness :
    PossiblePairsSuffice (fun (i : Option (Fin 3)) (x : Fin 3) => ∀ j ∈ i, x ≠ j) :=
  possiblePairsSuffice_of_hub none fun _ _ _ _ _ _ => by simp

/-- With three observers, possible records that agree in pairs always combine exactly when known ones do:
some observer watches everything the other two share. -/
theorem possiblePairsSuffice_three {A : Fin 3 → L → Prop} [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A ↔
      ∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ := by
  refine ⟨PossiblePairsSuffice.known, fun h => ?_⟩
  have hm : ∃ m a b : Fin 3, (∀ i, i = m ∨ i = a ∨ i = b) ∧ ∀ x, A a x → A b x → A m x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, x1, x2, x0⟩ := hcon 0 1 2 (by decide)
    obtain ⟨y, y2, y0, y1⟩ := hcon 1 2 0 (by decide)
    obtain ⟨z, z0, z1, z2⟩ := hcon 2 0 1 (by decide)
    obtain ⟨i, a, b, c⟩ := (pairwise_suffices_iff.1 h).2 x y z ⟨fun e => x0 (e ▸ y0), 2, x2, y2⟩
      ⟨fun e => y1 (e ▸ z1), 0, y0, z0⟩ ⟨fun e => z2 (e ▸ x2), 1, z1, x1⟩
    fin_cases i
    exacts [x0 a, y1 b, z2 c]
  obtain ⟨m, a, b, hall, hab⟩ := hm
  refine possiblePairsSuffice_of_hub m fun i j hij x hi hj => ?_
  rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
    first
      | exact hi
      | exact hj
      | exact hab x hi hj
      | exact hab x hj hi
      | exact absurd rfl hij

namespace FourRecords

/-- Of four kinds, observer `i` watches the three other than `i`. -/
def Watches (i x : Fin 4) : Prop := x ≠ i

instance (i : Fin 4) : DecidablePred (Watches i) := fun x => inferInstanceAs (Decidable (x ≠ i))

/-- Any two kinds are watched together, and any three by one observer: records that agree in pairs have a
common history. -/
theorem pairwise_suffices (u : Fin 4 → List (Fin 4)) (hu : RecordsWithin Watches u)
    (ha : PairwiseAgree Watches u) : HasCommonHistory Watches u Set.univ := by
  have htog : ∀ x y : Fin 4, x ≠ y → (Together Watches).Adj x y := fun x y h =>
    ⟨h, (by unfold Watches; decide : ∀ x y : Fin 4, ∃ i, Watches i x ∧ Watches i y) x y⟩
  refine pairwise_suffices_iff.2 ⟨fun n hn => ⟨fun φ => ?_⟩, fun x y z _ _ _ => ?_⟩ u hu ha
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    -- the kinds at places `0` and `2` of the cycle would be neighbours
    have h : (SimpleGraph.cycleGraph (m + 4)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
      φ.map_rel_iff.1 (htog _ _ fun e => absurd (congrArg Fin.val (φ.injective e)) (by simp))
    rw [SimpleGraph.cycleGraph_adj'] at h
    simp only [Fin.sub_def] at h
    rw [Nat.mod_eq_of_lt (by omega), show m + 4 - 0 + 2 = 2 + (m + 4) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · exact (by unfold Watches; decide : ∀ x y z : Fin 4, ∃ i, Watches i x ∧ Watches i y ∧ Watches i z) x y z

/-- Each kind occurs once, and each observer knows only which of the three kinds it watches came in the
middle. -/
def middle : Fin 4 → List (List (Fin 4)) :=
  ![[[1, 2, 3], [3, 2, 1]], [[2, 3, 0], [0, 3, 2]], [[3, 0, 1], [1, 0, 3]], [[0, 1, 2], [2, 1, 0]]]

/-- **Possible records that agree in pairs and do not combine.**  Whatever came first is the middle of some
observer's three. -/
theorem middle_pairwise_no_history : PossibleWithin Watches (fun i => {u | u ∈ middle i}) ∧
    PossiblePairwise Watches (fun i => {u | u ∈ middle i}) ∧
    ¬ ∃ w, ∀ i, proj (Watches i) w ∈ middle i := by
  refine ⟨by unfold PossibleWithin; simp only [Set.mem_ofPred_eq]; decide,
    by unfold PossiblePairwise; simp only [Set.mem_ofPred_eq]; decide, ?_⟩
  rintro ⟨w, hw⟩
  cases w with
  | nil => exact absurd (hw 0) (by decide)
  | cons x t =>
    have h := hw (x + 2)
    rw [proj_cons_pos _ ((by unfold Watches; decide : ∀ y : Fin 4, Watches (y + 2) y) x)] at h
    exact (by decide : ∀ x : Fin 4, ∀ v ∈ middle (x + 2), v.head? ≠ some x) x _ h rfl

end FourRecords

end Examples

end Cascade.Histories.JointReturns.PossibleRecords
