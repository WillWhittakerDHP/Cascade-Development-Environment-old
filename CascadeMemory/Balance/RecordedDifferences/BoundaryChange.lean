import CascadeMemory.Balance.RecordedDifferences.UncappedOmission

/-!
# Records of disjoint zones and of nested boundaries

If nothing passes unrecorded between two disjoint zones, their records add. When each has a history, the least omission out of both
together is the sum of the two window bounds (`isLeast_omitted_add`). That premise is about the two boundaries, and a single
record cannot state it.

Volumes across nested boundaries do not add: what leaves the inner one may stay in the rest of the outer zone, leave
the outer one through a recorded outflow, or leave it unrecorded, and in the last case one volume is counted at both. A forced omission at the inner
boundary alone forces none at the outer one and does not exclude one (`nested_omission_open`).

What passes from one boundary to the other is fixed by the record of the rest of the outer zone. Over a window, what
that zone can take up is its room less its recorded net inflow. The surplus of the inner record beyond that is omitted
at the outer boundary, and the surplus of the outer record beyond what the rest can supply is omitted at the inner one
(`nested_surplus_le`). Without an upper bound on the storage in the rest, neither inequality says anything. A failed
account at one boundary leaves no history of both, whatever the other shows.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}
variable {L U r cap s h L' U' r' cap' s' h' : ℕ → F}

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem R_add_fun (f g : ℕ → F) (a b : ℕ) : R (f + g) a b = R f a b + R g a b := sum_add_distrib

/-- `h + h'` is the omitted outflow of both zones together only if nothing passes unrecorded between them. -/
theorem IsHistory.add (H : IsHistory m L U r cap s h) (H' : IsHistory m L' U' r' cap' s' h') :
    IsHistory m (L + L') (U + U') (r + r') (cap + cap') (s + s') (h + h') := by
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩
  · exact ⟨add_le_add (H.band i hi).1 (H'.band i hi).1, add_le_add (H.band i hi).2 (H'.band i hi).2⟩
  · obtain ⟨p, q, e⟩ := H.step i h1 h2
    obtain ⟨p', q', e'⟩ := H'.step i h1 h2
    exact ⟨add_nonneg p p', add_le_add q q', by simp only [Pi.add_apply]; linarith⟩

theorem isLeast_omitted_add (H : ∃ s h : ℕ → F, IsHistory m L U r cap s h)
    (H' : ∃ s h : ℕ → F, IsHistory m L' U' r' cap' s h) :
    IsLeast {x | ∃ s h s' h' : ℕ → F, IsHistory m L U r cap s h ∧ IsHistory m L' U' r' cap' s' h' ∧
      x = R (h + h') 0 m} (omittedBound m L U r + omittedBound m L' U' r') := by
  obtain ⟨⟨s, h, H, e⟩, low⟩ := isLeast_omitted H
  obtain ⟨⟨s', h', H', e'⟩, low'⟩ := isLeast_omitted H'
  refine ⟨⟨s, h, s', h', H, H', by rw [e, e', R_add_fun]⟩, ?_⟩
  rintro x ⟨s, h, s', h', H, H', rfl⟩
  rw [R_add_fun]
  exact add_le_add (low ⟨s, h, H, rfl⟩) (low' ⟨s', h', H', rfl⟩)

/-- The inner record is `s, r, h` and the outer one `s', r', h'`. The rest of the outer zone holds `s' - s`, between
`l` and `u`, and has recorded net inflow `r' - r`. -/
theorem nested_surplus_le {l u : ℕ → F} (H : IsHistory m L U r cap s h) (H' : IsHistory m L' U' r' cap' s' h')
    (hw : ∀ i, i ≤ m → l i ≤ s' i - s i ∧ s' i - s i ≤ u i) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    (R r a b + L a - U b) - (u b - l a - (R r' a b - R r a b)) ≤ R h' a b ∧
      (R r' a b + L' a - U' b) - (u a - l b + (R r' a b - R r a b)) ≤ R h a b := by
  have := H.diff hab hb
  have := H'.diff hab hb
  have := H.band a (hab.trans hb)
  have := H.band b hb
  have := H'.band a (hab.trans hb)
  have := H'.band b hb
  have := hw a (hab.trans hb)
  have := hw b hb
  constructor <;> linarith

/-- One interval, and 1 recorded in at both boundaries. The inner zone is empty at both cuts, the outer one empty at
first and holding at most 1 at the end. -/
theorem nested_omission_open :
    (∀ cap s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) cap s h → h 1 = 1) ∧
      ∀ x : ℚ, (∃ s h s' h' : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) h s h ∧
        IsHistory 1 (fun _ => 0) (fun i => if i = 0 then 0 else 1) (fun _ => 1) h' s' h' ∧
          (∀ i ≤ 1, s i ≤ s' i) ∧ h' 1 = x) ↔ 0 ≤ x ∧ x ≤ 1 := by
  refine ⟨fun cap s h H => ?_, fun x => ⟨?_, fun ⟨h0, h1⟩ => ?_⟩⟩
  · have := H.band 0 (by norm_num); have := H.band 1 le_rfl; have := (H.step 1 le_rfl le_rfl).2.2
    norm_num at *; linarith
  · rintro ⟨-, -, s, h, -, H, -, rfl⟩
    have := H.band 0 (by norm_num); have := H.band 1 le_rfl; have := H.step 1 le_rfl le_rfl
    norm_num at *; constructor <;> linarith
  · refine ⟨fun _ => 0, fun _ => 1, fun i => if i = 0 then 0 else 1 - x, fun _ => x,
      ⟨fun _ _ => by simp, fun _ _ _ => by norm_num⟩, ⟨fun i _ => ?_, fun i h1 h2 => ?_⟩, fun i _ => ?_, rfl⟩
    · split_ifs <;> constructor <;> linarith
    · obtain rfl : i = 1 := by omega
      norm_num [h0]
    · dsimp only; split_ifs <;> linarith

end Cascade.Balance.RecordedDifferences
