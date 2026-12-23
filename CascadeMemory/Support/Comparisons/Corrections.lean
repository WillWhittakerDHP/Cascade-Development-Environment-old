import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Comparisons that change what the premises say

Let an act `t` leave the content `ret t`, and let the warranting contents form an upper set.  Then the acts that keep the
answer warranted can be any family that respects the order of contents (`exists_lift_eq_iff`), and a result at one act
speaks of another only when their contents are comparable (`determined_lift_iff`).  Removing a source whose loss changes
the other premises is such an act.  Assigning a value to every premise is another: contents of different assignments are
never comparable, so any family of assignments occurs (`exists_lift_assignment_eq`), and a menu determines only the
assignments on it (`determined_all_iff`).

When the acts are ordered and survival is monotone in them, as when a correction can only help, two rivals agree on a
menu closed downward, with finitely many acts below each act on it, iff they have the same minimal members there
(`agree_iff_minimal_of_isLowerSet`).  So corrections of at most `h` premises identify a rival among those whose minimal
sets of corrections have at most `h` members.  Deletions of at most `h` premises are ordered in the same way on any
catalogue, finite or not: for upper `U` the destructive deletions are closed upward, so two rivals agree on these
deletions iff they have the same minimal destructive ones among them.

Blocking by a set `B` of sources is one such family: the retained sets that still meet `B`.  Comparing two of these on
bounded deletions is comparing survival depth (`agree_delMenu_meeting_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

section Content

variable {T X : Type} [Preorder X] {ret : T → X}

theorem exists_lift_eq_iff {F : Set T} :
    (∃ U, IsUpperSet U ∧ lift ret U = F) ↔ ∀ s ∈ F, ∀ t, ret s ≤ ret t → t ∈ F := by
  constructor
  · rintro ⟨U, hU, rfl⟩ s hs t h
    exact hU h hs
  · refine fun h => ⟨upperClosure (ret '' F), (upperClosure _).upper, Set.ext fun t => ⟨?_, fun ht => ⟨_, ⟨t, ht, rfl⟩, le_rfl⟩⟩⟩
    rintro ⟨_, ⟨s, hs, rfl⟩, hle⟩
    exact h s hs t hle

theorem determined_lift_iff {P N : Set T} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ ret p ≤ ret n) (t : T) :
    (∀ U V, IsUpperSet U → IsUpperSet V → Fits P N (lift ret U) → Fits P N (lift ret V) →
      (t ∈ lift ret U ↔ t ∈ lift ret V)) ↔ (∃ p ∈ P, ret p ≤ ret t) ∨ ∃ n ∈ N, ret t ≤ ret n := by
  have := determined_iff (P := ret '' P) (N := ret '' N) (by simpa using h) (ret t)
  simpa [Determined, Fits, lift] using this

end Content

theorem exists_lift_assignment_eq {C V : Type} (F : Set (C → V)) :
    ∃ U : Set (Set (C × V)), IsUpperSet U ∧ lift (fun v => {x | v x.1 = x.2}) U = F :=
  exists_lift_eq_iff.2 fun s hs t h => (funext fun c => (h (rfl : s (c, s c).1 = _)).symm : s = t) ▸ hs

/-- `determined_iff` without the condition that the rivals are upper sets. -/
theorem determined_all_iff {X : Type} {P N : Set X} (h : Disjoint P N) (K₀ : X) :
    (∀ U V, Fits P N U → Fits P N V → (K₀ ∈ U ↔ K₀ ∈ V)) ↔ K₀ ∈ P ∪ N := by
  constructor
  · intro H
    have := H P Nᶜ ⟨subset_rfl, fun _ hn hp => Set.disjoint_left.1 h hp hn⟩
      ⟨fun _ hp hn => Set.disjoint_left.1 h hp hn, fun _ hn hc => hc hn⟩
    by_contra hn
    exact hn (.inl (this.2 fun hN => hn (.inr hN)))
  · rintro (hK | hK) U V hU hV
    · exact iff_of_true (hU.1 hK) (hV.1 hK)
    · exact iff_of_false (hU.2 _ hK) (hV.2 _ hK)

theorem agree_iff_minimal_of_isLowerSet {X : Type} [PartialOrder X] {M U V : Set X} (hM : IsLowerSet M)
    (hf : ∀ K ∈ M, (Set.Iic K).Finite) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree M U V ↔ ∀ K ∈ M, (Minimal (· ∈ U) K ↔ Minimal (· ∈ V) K) := by
  have h1 {U V : Set X} (h : Agree M U V) {K : X} (hK : K ∈ M) (hm : Minimal (· ∈ U) K) : Minimal (· ∈ V) K :=
    ⟨(h K hK).1 hm.1, fun L hL hle => hm.2 ((h L (hM hle hK)).2 hL) hle⟩
  have h2 {U V : Set X} (hV : IsUpperSet V) (h : ∀ K ∈ M, Minimal (· ∈ U) K → Minimal (· ∈ V) K) {K : X} (hK : K ∈ M)
      (hKU : K ∈ U) : K ∈ V := by
    obtain ⟨L, hle, hL⟩ := ((hf K hK).inter_of_left U).exists_le_minimal ⟨le_rfl, hKU⟩
    exact hV hle (h L (hM hle hK) ⟨hL.1.2, fun J hJ hJL => hL.2 ⟨hJL.trans hle, hJ⟩ hJL⟩).1
  exact ⟨fun h K hK => ⟨h1 h hK, h1 h.symm hK⟩,
    fun h K hK => ⟨h2 hV (fun K hK => (h K hK).1) hK, h2 hU (fun K hK => (h K hK).2) hK⟩⟩

section Blocking

variable {S : Type} [Fintype S] [DecidableEq S]

/-- For the retained sets that still meet `B`, the sources blocking one case, a deletion is destructive iff it contains
`B`, so `B` is the only minimal destructive set. -/
theorem destructive_meeting_iff {B Y : Finset S} : Destructive {K | (K ∩ B).Nonempty} Y ↔ B ⊆ Y := by
  rw [Destructive, Set.mem_setOf_eq, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
    disjoint_comm, ← le_compl_iff_disjoint_right, compl_compl]

/-- Survival at one case under deletions of at most `h` sources is the general comparison of upper families on the menu
`delMenu h`, taken at the families of retained sets that meet the blocking set.  There `agree_delMenu_iff_minimal` becomes
`Cascade.Withdrawal.SurvivalDepth.sameAtDepth_iff`. -/
theorem agree_delMenu_meeting_iff {h : ℕ} {A B : Finset S} :
    Agree (delMenu h) {K | (K ∩ A).Nonempty} {K | (K ∩ B).Nonempty} ↔ Withdrawal.SurvivalDepth.SameAtDepth h A B := by
  simp only [agree_delMenu_iff, destructive_meeting_iff, Withdrawal.SurvivalDepth.SameAtDepth]

end Blocking

end Cascade.Support.Comparisons
