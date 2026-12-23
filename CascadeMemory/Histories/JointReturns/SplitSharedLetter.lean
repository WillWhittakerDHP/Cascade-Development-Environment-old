import CascadeMemory.Histories.JointReturns.BlockReturns
import CascadeMemory.Histories.JointReturns.AllSharedLetters
import CascadeMemory.Histories.JointReturns.CourseRecurrence

/-!
# Making a shared letter private

The shared letter `t` is split in two: in `u` it becomes `some t`, a letter of `A` alone, and in `v` it becomes
`none`, a letter of `B` alone; every other letter `a` becomes `some a`, in the alphabets it was in (`splitA`,
`splitB`, `rename`).  Positions, and so the state sequences, are unchanged.  A cut is consistent afterwards exactly
when its two prefixes agree on the shared letters other than `t` (`consistentCut_split_iff`), so every consistent cut
stays consistent.  Hence, for words that agree on their shared letters, a possible return stays possible
(`possibleReturn_split`), and a return at fixed cuts afterwards was one before (`identifiedReturn_of_split`): a cut that becomes consistent is incomparable with another
consistent cut.  Whether a state certain to recur afterwards was certain to recur before is asked
(`certainState_of_split`).  Certain return is monotone in neither direction, possible return can be created, and
certain state and return at fixed cuts can be lost (`Examples.SplitLetter.return_created`,
`Examples.SplitLetter.returns_lost`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts BlockReturns

variable {L X Y : Type} [DecidableEq L] (A B : L → Prop) [DecidablePred A] [DecidablePred B] (t : L)

/-- The first alphabet after the split: `some a` for `a` in `A`. -/
def splitA : Option L → Prop
  | none => False
  | some a => A a

/-- The second alphabet after the split: `none`, the second part's copy of `t`, and `some a` for `a ≠ t` in `B`. -/
def splitB : Option L → Prop
  | none => True
  | some a => B a ∧ a ≠ t

/-- The letters of the second word after the split. -/
def rename (a : L) : Option L := if a = t then none else some a

instance : DecidablePred (splitA A)
  | none => inferInstanceAs (Decidable False)
  | some a => inferInstanceAs (Decidable (A a))

instance : DecidablePred (splitB B t)
  | none => inferInstanceAs (Decidable True)
  | some a => inferInstanceAs (Decidable (B a ∧ a ≠ t))

theorem consistentCut_split_iff {u v : List L} {c : ℕ × ℕ} :
    ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) c ↔
      IsCut u v c ∧ proj (fun a => (A a ∧ B a) ∧ a ≠ t) (u.take c.1) =
        proj (fun a => (A a ∧ B a) ∧ a ≠ t) (v.take c.2) := by
  have hu : ∀ x : List L, proj (fun a => splitA A a ∧ splitB B t a) (x.map some) =
      (proj (fun a => (A a ∧ B a) ∧ a ≠ t) x).map some := fun x => by
    simp only [proj, List.filter_map]
    exact congrArg _ (List.filter_congr fun a _ => by
      simp only [Function.comp, splitA, splitB]; by_cases ha : A a <;> by_cases hb : B a <;> by_cases e : a = t <;> simp [ha, hb, e])
  have hv : ∀ x : List L, proj (fun a => splitA A a ∧ splitB B t a) (x.map (rename t)) =
      (proj (fun a => (A a ∧ B a) ∧ a ≠ t) x).map some := fun x => by
    induction x with
    | nil => rfl
    | cons a x ih =>
      by_cases h : a = t
      · subst h; simpa [proj, rename, splitA] using ih
      · by_cases h' : A a ∧ B a <;> simp_all [proj, rename, splitA, splitB]
  simp only [ConsistentCut, IsCut, List.length_map, ← List.map_take, hu, hv,
    (List.map_injective_iff.2 (Option.some_injective L)).eq_iff]

variable {A B t} {u v : List L} {c : ℕ × ℕ}

theorem consistentCut_split_of (h : ConsistentCut A B u v c) :
    ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) c := by
  refine (consistentCut_split_iff A B t).2 ⟨h.1, ?_⟩
  have e := congrArg (proj fun a => (A a ∧ B a) ∧ a ≠ t) h.2
  rwa [proj_proj_of_imp _ _ fun _ _ h => h.1, proj_proj_of_imp _ _ fun _ _ h => h.1] at e

/-- Cuts consistent once `t` is no longer shared, one with fewer shared occurrences before it in `u` than in `v`:
another such cut lies later in `u` and earlier in `v`. -/
theorem exists_incomparable (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) {i j : ℕ}
    (he : proj (fun a => (A a ∧ B a) ∧ a ≠ t) (u.take i) = proj (fun a => (A a ∧ B a) ∧ a ≠ t) (v.take j))
    (hlt : block A B u i < block A B v j) :
    ∃ i' j', i < i' ∧ j' < j ∧ i' ≤ u.length ∧ j' ≤ v.length ∧
      proj (fun a => (A a ∧ B a) ∧ a ≠ t) (u.take i') = proj (fun a => (A a ∧ B a) ∧ a ≠ t) (v.take j') := by
  have pre : ∀ x k, proj (fun a => A a ∧ B a) (x.take k) = (proj (fun a => A a ∧ B a) x).take (block A B x k) :=
    fun x k => List.prefix_iff_eq_take.1 (shared_take_prefix A B x k)
  have s0 : ∀ x : List L, proj (fun a => (A a ∧ B a) ∧ a ≠ t) x =
      proj (fun a => (A a ∧ B a) ∧ a ≠ t) (proj (fun a => A a ∧ B a) x) :=
    fun x => (proj_proj_of_imp _ _ fun _ _ h => h.1).symm
  have hn := block_le A B v j
  obtain ⟨i', hi', bi⟩ := exists_block_eq A B u (n := block A B u i + 1) (by rw [hj]; omega)
  obtain ⟨j', hj', bj⟩ := exists_block_eq A B v (n := block A B u i) (by omega)
  have lt1 : i < i' := by by_contra h; have := block_mono A B u (not_lt.1 h); omega
  have lt2 : j' < j := by by_contra h; have := block_mono A B v (not_lt.1 h); omega
  refine ⟨i', j', lt1, lt2, hi', hj', ?_⟩
  rw [s0 (u.take i'), s0 (v.take j'), pre u i', pre v j', bi, bj, hj]
  rw [s0 (u.take i), s0 (v.take j), pre u i, pre v j, hj] at he
  have p1 := proj_take_prefix (fun a => (A a ∧ B a) ∧ a ≠ t) (proj (fun a => A a ∧ B a) v)
    (Nat.le_succ (block A B u i))
  have p2 := proj_take_prefix (fun a => (A a ∧ B a) ∧ a ≠ t) (proj (fun a => A a ∧ B a) v)
    (show block A B u i + 1 ≤ block A B v j by omega)
  rw [← he] at p2
  exact (p1.eq_of_length (le_antisymm p1.length_le p2.length_le)).symm

theorem split_joinable (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) :
    (∀ a ∈ u.map some, splitA A a) ∧ (∀ b ∈ v.map (rename t), splitB B t b) ∧
      proj (fun a => splitA A a ∧ splitB B t a) (u.map some) =
        proj (fun a => splitA A a ∧ splitB B t a) (v.map (rename t)) := by
  refine ⟨by simpa [splitA] using hu, ?_, ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, rename]
    intro a ha; split_ifs with h <;> simp [splitB, h, hv a ha]
  · have := (consistentCut_split_of (t := t) (c := (u.length, v.length)) ⟨⟨le_rfl, le_rfl⟩, by simpa using hj⟩).2
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this

variable (sA : ℕ → X) (sB : ℕ → Y)

theorem possibleReturn_split (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (h : PossibleReturn A B u v sA sB) :
    PossibleReturn (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB := by
  obtain ⟨hu', hv', hj'⟩ := split_joinable (t := t) hu hv hj
  obtain ⟨c₁, c₂, hle, hne, h₁, h₂, eA, eB⟩ := (possibleReturn_iff A B hu hv hj sA sB).1 h
  exact (possibleReturn_iff _ _ hu' hv' hj' sA sB).2
    ⟨c₁, c₂, hle, hne, consistentCut_split_of h₁, consistentCut_split_of h₂, eA, eB⟩

theorem identifiedReturn_of_split (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v)
    (h : IdentifiedReturn (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB) :
    IdentifiedReturn A B u v sA sB := by
  obtain ⟨hu', hv', hj'⟩ := split_joinable (t := t) hu hv hj
  have back : ∀ c, ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) c →
      (∀ d, ConsistentCut (splitA A) (splitB B t) (u.map some) (v.map (rename t)) d → c ≤ d ∨ d ≤ c) →
      ConsistentCut A B u v c := by
    rintro ⟨i, j⟩ hc hcomp
    obtain ⟨hcut, he⟩ := (consistentCut_split_iff A B t).1 hc
    by_contra hn
    rw [consistentCut_iff_block A B hj, not_and] at hn
    rcases lt_or_gt_of_ne (hn hcut) with hlt | hlt
    · obtain ⟨i', j', h1, h2, h3, h4, e⟩ := exists_incomparable hj he hlt
      have := hcomp (i', j') ((consistentCut_split_iff A B t).2 ⟨⟨h3, h4⟩, e⟩)
      simp only [Prod.mk_le_mk] at this; omega
    · obtain ⟨j', i', h1, h2, h3, h4, e⟩ := exists_incomparable hj.symm he.symm hlt
      have := hcomp (i', j') ((consistentCut_split_iff A B t).2 ⟨⟨h4, h3⟩, e.symm⟩)
      simp only [Prod.mk_le_mk] at this; omega
  rw [identifiedReturn_iff_consistent _ _ hu' hv' hj'] at h
  obtain ⟨c₁, c₂, hne, eA, eB, k₁, k₂, m₁, m₂⟩ := h
  exact (identifiedReturn_iff_consistent A B hu hv hj sA sB).2 ⟨c₁, c₂, hne, eA, eB, back c₁ k₁ m₁, back c₂ k₂ m₂,
    fun d hd => m₁ d (consistentCut_split_of hd), fun d hd => m₂ d (consistentCut_split_of hd)⟩

/-- A state certain to recur after `t` is made private was certain to recur before.  By hand: if some joint word
before visits a state `p` at most once, refine each `t` in it to `some t, none` or `none, some t`, choosing an order
whose intermediate state is not `p`; if both intermediate states were `p`, the word would visit `p` before and after
that `t`.  Whether a certain state is reached at fixed cuts is `certain_course_begins_at_fixed_cuts`. -/
def certainState_of_split : Cascade.Wanted :=
  ⟨∀ (L X Y : Type) [DecidableEq L] (A B : L → Prop) [DecidablePred A] [DecidablePred B] (t : L) (u v : List L)
    (sA : ℕ → X) (sB : ℕ → Y), (∀ a ∈ u, A a) → (∀ b ∈ v, B b) →
    proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v →
    CertainState (splitA A) (splitB B t) (u.map some) (v.map (rename t)) sA sB → CertainState A B u v sA sB⟩

end Cascade.Histories.JointReturns.UnavoidableCuts

namespace Cascade.Histories.JointReturns.UnavoidableCuts.Examples.SplitLetter

open OrderedCuts UnavoidableCuts

/-! The letter `true` is shared and the one split; `false` is a letter of `B` alone. -/

def A : Bool → Prop := (· = true)
def B : Bool → Prop := fun _ => True
instance : DecidablePred A := fun x => inferInstanceAs (Decidable (x = true))
instance : DecidablePred B := fun _ => inferInstanceAs (Decidable True)

theorem merges_split_one : merges (splitA A) (splitB B true) 2 [some true] [none] =
    [[some true, none], [none, some true]] := by decide

/-- `u = v = [t]`, states `0, 0` and `0, 1`: no return before; after the split both joint words return. -/
theorem return_created :
    ¬ PossibleReturn A B [true] [true] (fun _ => 0) id ∧
      CertainReturn (splitA A) (splitB B true) ([true].map some) ([true].map (rename true)) (fun _ => 0) id := by
  refine ⟨fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨k₁, k₂, h12, -, -, e⟩ := ((grades_tfae_of_all_shared A B (u := [true]) (v := [true]) (by decide) (by decide) rfl (fun _ => 0) id).out 1 5).1 h
    exact h12.ne e
  · have hw : w ∈ [[some true, none], [none, some true]] := by
      rw [← merges_split_one]; exact (realizes_iff_mem_merges _ _).1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide⟩

theorem merges_lost : ∀ w ∈ merges A B 4 [true] [false, false, true], w = [false, false, true] := by decide

/-- `u = [t]`, `v = [b, b, t]`, states `0, 1` and `0, 1, 0, 2`: before, the one joint word returns at the fixed cuts
`(0, 0)` and `(0, 2)`; after the split, `b, t, b, t'` does not return. -/
theorem returns_lost :
    IdentifiedReturn A B [true] [false, false, true] id (fun j => [0, 1, 0, 2].getD j 0) ∧
      ¬ CertainReturn (splitA A) (splitB B true) ([true].map some) ([false, false, true].map (rename true)) id
        (fun j => [0, 1, 0, 2].getD j 0) := by
  refine ⟨⟨(0, 0), (0, 2), Prod.lt_iff.2 (.inr ⟨le_rfl, by decide⟩), ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, fun w hw => ?_⟩, fun h => ?_⟩
  · obtain rfl := merges_lost w ((realizes_iff_mem_merges _ _).1 hw)
    exact ⟨⟨0, by decide, by decide, by decide⟩, ⟨2, by decide, by decide, by decide⟩⟩
  · obtain ⟨k₁, k₂, h12, hk, e⟩ := h [some false, some true, some false, none] ⟨by decide, by decide, by decide⟩
    have r : ∀ k₂ < 5, ∀ k₁ < k₂, jointState (splitA A) (splitB B true) id (fun j => [0, 1, 0, 2].getD j 0)
        [some false, some true, some false, none] k₁ ≠ jointState (splitA A) (splitB B true) id
        (fun j => [0, 1, 0, 2].getD j 0) [some false, some true, some false, none] k₂ := by decide
    exact r k₂ (by simp at hk; omega) k₁ h12 e

end Cascade.Histories.JointReturns.UnavoidableCuts.Examples.SplitLetter
