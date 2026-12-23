import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# The order a claim needs, and that the path bounds are attained

By `invariant_certain_iff` the order a claim `C` needs over `B` is the least `d` with `LocallyRefutable d B C`: for
every case of `B` where `C` fails, at most `d` bays that include, for each case of `B` where `C` holds, one where the
two differ.  So a failing case from which a change in any single one of `n` bays leads to a case of `B` where `C` holds
forces order at least `n` (`card_le_of_single_changes`).

That test is sufficient, not necessary: `crossed` reads two bays and needs order 3 over all cases, though no failing case
has more than two bays whose change alone repairs it (`crossed_order`).  Over all cases the order of a plan that reads
bays can be computed from its tree (`succeeds_locallyRefutable_iff`): bays `s` refute a failing case `x` exactly when
every branch that `x` leaves open once only its values on `s` are known ends at a bay known there to be bad
(`Plan.FailsOn`).  So the bound `k + 1` is attained exactly when some failing case has no such `s` of `k` bays or fewer.

Over all cases, "some bay of `s` is good" needs the full record of `s` (`someIn_locallyRefutable_iff`), while "bay `c`
is good" is refuted by the one bay `c` (`succeeds_locallyRefutable` for the plan that names `c` unread).  This separates
two orders of the quantifiers: that one bay is good under every reading is decided by the pool, but that under every
reading some bay is good can need the full joint record.

The bound `k * m + 1` for `k` observations of `m` bays each is attained by some plan for every `k` and `m`
(`screen_locallyRefutable_iff`); over a smaller background the order can be far below it.

The criterion on the tree is for plans that read single bays, over all cases.  Three things remain open: a structural
description of the order of such a plan over a smaller background, one of the exact order of a plan over a menu, and
which plans over a menu attain `k * m + 1`.  The identifying patterns of a background (`forall_locallyRefutable_iff`)
give the order that serves every claim at once, so only an upper bound for one plan.
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*}

theorem card_le_of_single_changes {d : ℕ} {B : Family I V} {C : Case I V → Prop} (h : LocallyRefutable d B C)
    {x : Case I V} (hx : B x) (hC : ¬ C x) (s : Finset I)
    (hs : ∀ i ∈ s, ∃ y, B y ∧ C y ∧ ∀ j, j ≠ i → x j = y j) : s.card ≤ d := by
  obtain ⟨t, ht, ref⟩ := h x hx hC
  refine (Finset.card_le_card fun i hi => ?_).trans ht
  obtain ⟨y, hy, hCy, e⟩ := hs i hi
  by_contra hit
  exact ref y hy hCy fun j hj => e j (ne_of_mem_of_not_mem hj hit)

theorem someIn_locallyRefutable_iff {d : ℕ} (s : Finset I) :
    LocallyRefutable d (fun _ : Case I Bool => True) (fun x => ∃ i ∈ s, x i = true) ↔ s.card ≤ d := by
  classical
  refine ⟨fun h => card_le_of_single_changes h (x := fun _ => false) trivial (by simp) s fun i hi =>
    ⟨fun j => decide (j = i), trivial, ⟨i, hi, by simp⟩, fun j hj => by simp [hj]⟩, fun h x _ hx => ⟨s, h, ?_⟩⟩
  rintro y - ⟨i, hi, hy⟩ e
  exact hx ⟨i, hi, (e i hi).trans hy⟩

/-- The plan names a bad bay at the end of every branch open to a case whose value at each bay `i` lies in `ρ i`; a
branch that reads `i` and finds `v` leaves only `v` there. -/
def Plan.FailsOn [DecidableEq I] (good : V → Prop) : {k : ℕ} → Plan I V k → (I → Set V) → Prop
  | _, .name i, ρ => ∀ v ∈ ρ i, ¬ good v
  | _, .read i next, ρ => ∀ v ∈ ρ i, (next v).FailsOn good (Function.update ρ i {v})

theorem Plan.failsOn_iff [DecidableEq I] (good : V → Prop) {k : ℕ} (p : Plan I V k) (ρ : I → Set V)
    (hρ : ∀ i, (ρ i).Nonempty) : p.FailsOn good ρ ↔ ∀ y, (∀ i, y i ∈ ρ i) → ¬ Succeeds good p y := by
  induction p generalizing ρ with
  | name i =>
    refine ⟨fun h y hy => h _ (hy i), fun h v hv => ?_⟩
    choose x hx using hρ
    have := h (Function.update x i v) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hv
      · simpa [hj] using hx j
    simpa [Succeeds, run] using this
  | read i next ih =>
    have hu (v : V) (j : I) : (Function.update ρ i {v} j).Nonempty := by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using hρ j
    simp only [FailsOn, ih _ _ (hu _)]
    constructor
    · intro h y hy
      refine h (y i) (hy i) y fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using hy j
    · intro h v hv y hy
      obtain rfl : y i = v := by simpa using hy i
      refine h y fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact hv
      · simpa [hj] using hy j

theorem succeeds_locallyRefutable_iff [DecidableEq I] (good : V → Prop) {k d : ℕ} (p : Plan I V k) :
    LocallyRefutable d (fun _ => True) (Succeeds good p) ↔
      ∀ x, ¬ Succeeds good p x → ∃ s : Finset I, s.card ≤ d ∧ p.FailsOn good fun i => {v | i ∈ s → x i = v} := by
  simp only [LocallyRefutable, true_implies]
  refine forall₂_congr fun x _ => exists_congr fun s => and_congr_right fun _ => ?_
  rw [Plan.failsOn_iff _ _ _ fun i => ⟨x i, fun _ => rfl⟩]
  exact forall_congr' fun y => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- Read bay 0.  If it is bad, read bay 1 and name 0 or 2 as it is good or bad; if it is good, read bay 2 and name 3 or
1 as it is good or bad. -/
def crossed : Plan (Fin 4) Bool 2 :=
  .read 0 fun a => if a then .read 2 fun b => if b then .name 3 else .name 1
    else .read 1 fun b => if b then .name 0 else .name 2

theorem crossed_order :
    ¬ LocallyRefutable 2 (fun _ => True) (Succeeds (· = true) crossed) ∧
    ∀ x, ¬ Succeeds (· = true) crossed x → ∀ s : Finset (Fin 4),
      (∀ i ∈ s, ∃ y, Succeeds (· = true) crossed y ∧ ∀ j, j ≠ i → x j = y j) → s.card ≤ 2 := by
  simp only [LocallyRefutable, Succeeds, true_implies]
  constructor <;> decide +kernel

section Screen

variable {O : Type*} {m : ℕ}

/-- The reply to observation `o`: whether some bay of its block of `m` is good. -/
def blockReply (o : O) (x : Case (O × Fin m ⊕ Bool) Bool) : Bool := decide (∃ j, x (.inl (o, j)) = true)

/-- Observe the blocks in `l` in turn.  At the first good reply name the extra bay `true`; if there is none, name the
extra bay `false`. -/
def screen : (l : List O) → MPlan (O × Fin m ⊕ Bool) O Bool l.length
  | [] => .name (.inr false)
  | o :: l => .ask o fun b => if b then .name (.inr true) else screen l

theorem mrun_screen (l : List O) (x : Case (O × Fin m ⊕ Bool) Bool) :
    mrun blockReply (screen l) x = .inr (decide (∃ o ∈ l, ∃ j, x (.inl (o, j)) = true)) := by
  induction l with
  | nil => simp [screen, mrun]
  | cons o l ih =>
    by_cases h : ∃ j, x (.inl (o, j)) = true
    · simp [screen, mrun, blockReply, h]
    · simp only [screen, mrun, blockReply, h, decide_false, Bool.false_eq_true, if_false, List.mem_cons,
        exists_eq_or_imp, false_or]
      exact ih

theorem screen_locallyRefutable_iff {d : ℕ} {l : List O} (hl : l.Nodup) :
    LocallyRefutable d (fun _ : Case (O × Fin m ⊕ Bool) Bool => True)
      (fun x => x (mrun blockReply (screen l) x) = true) ↔ l.length * m + 1 ≤ d := by
  classical
  constructor
  · intro h
    let s : Finset (O × Fin m ⊕ Bool) := (l.toFinset ×ˢ Finset.univ).disjSum {false}
    have hs : s.card = l.length * m + 1 := by simp [s, List.toFinset_card_of_nodup hl]
    rw [← hs]
    refine card_le_of_single_changes h (x := fun i => decide (i = .inr true)) trivial (by simp [mrun_screen]) s ?_
    intro i hi
    refine ⟨fun j => decide (j = .inr true ∨ j = i), trivial, ?_, fun j hj => by simp [hj]⟩
    rcases i with ⟨o, j⟩ | b
    · have : o ∈ l := by simpa [s] using hi
      simp [mrun_screen, this]
    · obtain rfl : b = false := by simpa [s] using hi
      simp [mrun_screen]
  · intro h x hx hC
    have hsupp (o : O) : Supported (fun _ => True) (blockReply (m := m) o)
        (Finset.univ.image fun j => .inl (o, j)) := by
      intro x y _ _ e
      simp only [blockReply]
      congr! 3 with j
      rw [e (.inl (o, j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    obtain ⟨s, hs, r⟩ := menu_locallyRefutable (m := m) hsupp
      (fun _ => Finset.card_image_le.trans (by simp)) (screen l) x hx hC
    exact ⟨s, hs.trans h, r⟩

end Screen

end Cascade.Records.PoolingCertificates
