import CascadeMemory.Withdrawal.Ledgers.EntryLedgerHorizon
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Entry ledgers: other repertoires at bounded and unbounded depth

Accepting whole documents instead of single clauses changes no bounded-depth equivalence.  With nothing only
recorded the horizon condition is that of deletions alone.  When entries can be accepted and never withdrawn,
a content keeps only whether it is accepted anywhere and, if it is not, where it is recorded.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger.Horizon

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-- Agreement after every word of at most `h` withdrawals and whole-document acceptances is `FutUpTo h`,
hence is characterized by `futUpTo_iff` and `futUpTo_horizon_iff`. -/
theorem futUpTo_pool_iff (h : ℕ) (S S' : State P D) :
    (∀ w : List (PoolOp D), w.length ≤ h →
      inForce (runOps actPool S w) = inForce (runOps actPool S' w)) ↔ FutUpTo h S S' := by
  -- for one content, a word of either kind has a word of the other, no longer, with the same effect
  have toOp : ∀ (p : P) (w : List (PoolOp D)), ∃ v : List (Op P D), v.length ≤ w.length ∧
      ∀ T : State P D, p ∈ inForce (runOps actPool T w) ↔ p ∈ inForce (runOps act T v) := by
    intro p w
    refine ⟨w.map fun | .withdraw d => .withdraw d | .acceptDoc d => .accept p d, by simp, fun T => ?_⟩
    simp only [mem_inForce_iff_status, status_runPool, status_runOps, List.foldl_map]
    refine exists_congr fun d => ?_
    congr! 3
    refine funext fun o => ?_
    cases o <;> simp [stepPool, stepAt]
  have toPool : ∀ (p : P) (v : List (Op P D)), ∃ w : List (PoolOp D), w.length ≤ v.length ∧
      ∀ T : State P D, p ∈ inForce (runOps act T v) ↔ p ∈ inForce (runOps actPool T w) := by
    intro p v
    refine ⟨v.filterMap fun
      | .withdraw d => some (.withdraw d)
      | .accept p' d => if p = p' then some (.acceptDoc d) else none, List.length_filterMap_le _ _,
      fun T => ?_⟩
    simp only [mem_inForce_iff_status, status_runPool, status_runOps, List.foldl_filterMap]
    refine exists_congr fun d => ?_
    congr! 3
    refine funext fun o => ?_
    rcases o with d' | ⟨p', d'⟩
    · rfl
    · by_cases hp : p = p' <;> simp [stepPool, stepAt, hp]
  constructor
  · intro H v hv; ext p
    obtain ⟨w, hw, e⟩ := toPool p v
    rw [e, e, H w (hw.trans hv)]
  · intro H w hw; ext p
    obtain ⟨v, hv, e⟩ := toOp p w
    rw [e, e, H v (hv.trans hw)]

theorem noSep_empty_iff (h : ℕ) (a a' : Finset D) :
    NoSep h a ∅ a' ∅ ∧ NoSep h a' ∅ a ∅ ↔ SurvivalDepth.SameAtDepth h a a' := by
  rw [SurvivalDepth.sameAtDepth_iff]
  simp only [NoSep, Finset.empty_subset, true_or, and_true]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact .inl (h2.antisymm h1)
    · exact .inr ⟨h2.trans_le (Finset.card_le_card h1), h2⟩
    · exact .inr ⟨h1, h1.trans_le (Finset.card_le_card h2)⟩
    · exact .inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · simp
    · exact ⟨.inr h1, .inr h2⟩

/-- With the same `n` accepted documents on both sides, a difference in the recorded ones outside them shows
from depth `n + 1` on.  By `futUpTo_horizon_iff`, a document accepted on the other side and not among those `n`
shows one step earlier, from depth `n` on. -/
theorem noSep_same_accepted_iff (h : ℕ) (a r r' : Finset D) :
    NoSep h a r a r' ∧ NoSep h a r' a r ↔ r \ a = r' \ a ∨ h ≤ a.card := by
  simp only [NoSep, subset_rfl, true_or, true_and]
  rw [← and_or_right]
  refine or_congr_left ?_
  simp only [Finset.ext_iff, Finset.subset_iff, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ d; have := @h1 d; have := @h2 d; tauto
  · intro H; constructor <;> intro d hd <;> have := H d <;> tauto

/-- **Acceptances only.** -/
theorem fut_accept_iff (S S' : State P D) :
    Fut act inForce (Set.range fun k : P × D => Op.accept k.1 k.2) S S' ↔
      ∀ p, (aF S p = ∅ ↔ aF S' p = ∅) ∧ (aF S p = ∅ → rF S p = rF S' p) := by
  have key : ∀ (T : State P D) (w : List (Op P D)),
      (∀ o ∈ w, o ∈ Set.range fun k : P × D => Op.accept k.1 k.2) → ∀ p,
      (p ∈ inForce (runOps act T w) ↔ aF T p ≠ ∅ ∨ ∃ d ∈ rF T p, Op.accept p d ∈ w) := by
    intro T w hw p
    have hW : ∀ d, Op.withdraw d ∉ w := fun d hd => by simpa using hw _ hd
    simp only [mem_inForce_runOps, reach, Set.mem_setOf_eq, hW, not_false_eq_true, true_and,
      ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_aF, mem_rF, exists_or]
  constructor
  · intro H p
    have h0 := Set.ext_iff.1 (H [] (by simp)) p
    rw [key S _ (by simp), key S' _ (by simp)] at h0
    have h0 : aF S p = ∅ ↔ aF S' p = ∅ := by simpa [not_iff_not] using h0
    refine ⟨h0, fun ha => Finset.ext fun d => ?_⟩
    have h1 := Set.ext_iff.1 (H [.accept p d] (by simp)) p
    rw [key S _ (by simp), key S' _ (by simp)] at h1
    simpa [ha, h0.1 ha] using h1
  · intro H w hw; ext p
    rw [key S w hw, key S' w hw]
    by_cases ha : aF S p = ∅
    · simp [ha, (H p).1.1 ha, (H p).2 ha]
    · simp [ha, mt (H p).1.2 ha]

end Cascade.Withdrawal.Ledgers.EntryLedger.Horizon
