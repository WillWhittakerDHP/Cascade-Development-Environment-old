import CascadeMemory.Observation.Calibration.CarryOver
import CascadeMemory.Observation.Calibration.Shift

/-!
# What readings settle under an account of the errors

Reading `i` is of subject `s i`, and is that subject's value plus an error: `Shift.reading (x ∘ s) e`.  An account is a
set of admitted pairs `(x, e)`.  Several instruments and subjects are the case `s = Prod.fst` on `J × κ`; in `Bool`
addition is `xor`, and shifting the errors on a subject by `true` complements them.

* Two histories read alike iff values and errors are shifted oppositely, one shift for each subject
  (`reading_comp_eq_iff`).  So two accounts agree on a target at all common readings iff the target ignores
  every shift from one into the other; with `A' = A` this says when an account settles a target (`agree_iff`).
* No history of `A` refutes `A'` iff each has a shift in `A'` (`readings_subset_iff`).  Accounts that differ by such
  shifts, chosen subject by subject, cannot be tested against each other.  If the readings of `A` are among those of
  `A'` but not conversely, only `A` can be refuted by a history of the other: so with an exception fixed in place
  inside an exception that may move.
* Readings alone exclude no errors and no values (`exists_values`, `exists_errors`); in particular they neither
  establish nor refute that an error stayed the same.
* For one yes/no value read by `n + 1` instruments, an account admits no two complementary error vectors and is maximal
  with that property iff every tuple of readings has exactly one decoding under it (`maximal_iff_existsUnique`); there
  are `2 ^ 2 ^ n` such accounts (`card_maximal_accounts`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration.Shift

variable {ι J κ G α : Type*} [AddCommGroup G]

theorem exists_values (w e : ι → G) : ∃ v, reading v e = w := ⟨w - e, by ext; simp [reading]⟩

theorem exists_errors (w v : ι → G) : ∃ e, reading v e = w := ⟨w - v, by ext; simp [reading]⟩

variable {s : ι → J}

theorem reading_comp_eq_iff {x x' : J → G} {e e' : ι → G} :
    reading (x ∘ s) e = reading (x' ∘ s) e' ↔ ∃ c, x' = x + c ∧ e' = e - c ∘ s := by
  constructor
  · refine fun h => ⟨x' - x, by simp, funext fun i => ?_⟩
    have := congrFun h i
    simp only [reading, Function.comp_apply, Pi.sub_apply] at this ⊢
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]; abel
  · rintro ⟨c, rfl, rfl⟩
    ext i; simp [reading]

theorem agree_iff {A A' : Set ((J → G) × (ι → G))} {q : (J → G) → α} :
    (∀ p ∈ A, ∀ p' ∈ A', reading (p.1 ∘ s) p.2 = reading (p'.1 ∘ s) p'.2 → q p.1 = q p'.1) ↔
      ∀ p ∈ A, ∀ c, (p.1 + c, p.2 - c ∘ s) ∈ A' → q p.1 = q (p.1 + c) := by
  refine forall₂_congr fun p _ => ⟨fun h c hc => h _ hc (reading_comp_eq_iff.2 ⟨c, rfl, rfl⟩), fun h => ?_⟩
  rintro ⟨x', e'⟩ hp' e
  obtain ⟨c, rfl, rfl⟩ := reading_comp_eq_iff.1 e
  exact h c hp'

theorem readings_subset_iff {A A' : Set ((J → G) × (ι → G))} :
    (fun p => reading (p.1 ∘ s) p.2) '' A ⊆ (fun p => reading (p.1 ∘ s) p.2) '' A' ↔
      ∀ p ∈ A, ∃ c, (p.1 + c, p.2 - c ∘ s) ∈ A' := by
  rw [Set.image_subset_iff]
  refine forall₂_congr fun p _ => ⟨?_, fun ⟨c, hc⟩ => ⟨_, hc, (reading_comp_eq_iff.2 ⟨c, rfl, rfl⟩).symm⟩⟩
  rintro ⟨⟨x', e'⟩, hp', e⟩
  obtain ⟨c, rfl, rfl⟩ := reading_comp_eq_iff.1 e.symm
  exact ⟨c, hp'⟩

/-- If, for each subject, no two admitted error vectors differ by a nonzero constant, and the vectors of different
subjects are admitted independently, the readings determine all the subjects together, hence every target. -/
theorem subjects_determined {D : J → Set (κ → G)} (hD : ∀ j, ∀ d ∈ D j, ∀ c, (fun k => d k - c) ∈ D j → c = 0)
    {x x' : J → G} {d d' : J → κ → G} (hd : ∀ j, d j ∈ D j) (hd' : ∀ j, d' j ∈ D j)
    (h : ∀ j, reading (fun _ => x j) (d j) = reading (fun _ => x' j) (d' j)) : x = x' := by
  funext j
  obtain ⟨c, hx, he⟩ := (reading_comp_eq_iff (s := fun _ : κ => ())
    (x := fun _ => x j) (x' := fun _ => x' j)).1 (h j)
  have h0 := hD j _ (hd j) (c ()) (by simpa [he, Pi.sub_def, Function.comp_def] using hd' j)
  simpa [h0] using (congrFun hx ()).symm

end Cascade.Observation.Calibration.Shift

namespace Cascade.Observation.Calibration.CarryOver.Mirror

theorem atMostOneChange_majority (x : Bool) (d : Fin 3 → Bool) (hd : weight d ≤ 1) :
    let t := triple x d
    x = (t 0 && t 1 || t 0 && t 2 || t 1 && t 2) := by
  revert x d; decide

theorem maximal_iff_existsUnique {κ : Type*} [Nonempty κ] {D : Set (κ → Bool)} :
    Maximal (fun D : Set (κ → Bool) => ∀ d ∈ D, (fun k => !d k) ∉ D) D ↔
      ∀ t : κ → Bool, ∃! x : Bool, (fun k => xor x (t k)) ∈ D := by
  have hx (t : κ → Bool) : (∃! x : Bool, (fun k => xor x (t k)) ∈ D) ↔ (t ∈ D ↔ (fun k => !t k) ∉ D) := by
    by_cases h : t ∈ D <;> by_cases h' : (fun k => !t k) ∈ D <;> simp [ExistsUnique, h, h']
  simp only [hx]
  refine ⟨fun h t => ⟨h.1 t, fun ht => by_contra fun htD => htD ?_⟩, fun h => ⟨fun d => (h d).1, ?_⟩⟩
  · refine h.2 (y := insert t D) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
    have hne (d : κ → Bool) : (fun k => !d k) ≠ d := fun e => by
      simpa using congrFun e (Classical.arbitrary κ)
    rintro d (rfl | hd) (e | hd')
    · exact hne _ e
    · exact ht hd'
    · exact ht (by simpa [← e] using hd)
    · exact h.1 d hd hd'
  · exact fun E hE hDE d hd => (h d).2 fun hd' => hE d hd (hDE hd')

theorem card_maximal_accounts (n : ℕ) :
    Nat.card {D : Set (Fin (n + 1) → Bool) // Maximal (fun D => ∀ d ∈ D, (fun k => !d k) ∉ D) D} = 2 ^ 2 ^ n := by
  have key (D : Set (Fin (n + 1) → Bool)) : Maximal (fun D => ∀ d ∈ D, (fun k => !d k) ∉ D) D ↔
      ∀ d, d ∈ D ↔ (fun k => !d k) ∉ D := by
    rw [maximal_iff_existsUnique]
    refine forall_congr' fun t => ?_
    by_cases h : t ∈ D <;> by_cases h' : (fun k => !t k) ∈ D <;> simp [ExistsUnique, h, h']
  let e : {D : Set (Fin (n + 1) → Bool) // ∀ d, d ∈ D ↔ (fun k => !d k) ∉ D} ≃ Set (Fin n → Bool) :=
    { toFun := fun D => {t | (Fin.cons false t : Fin (n + 1) → Bool) ∈ D.1}
      invFun := fun E => ⟨{d | (d 0 = false ∧ Fin.tail d ∈ E) ∨ (d 0 = true ∧ (fun k => !Fin.tail d k) ∉ E)}, by
        intro d; cases h : d 0 <;> simp [h, Fin.tail, Fin.tail_def]⟩
      left_inv := fun D => by
        ext d
        obtain ⟨b, t, rfl⟩ : ∃ b t, d = Fin.cons b t := ⟨d 0, Fin.tail d, (Fin.cons_self_tail d).symm⟩
        cases b
        · simp
        · have h := D.2 (Fin.cons true t)
          have : (fun k => !(Fin.cons true t : Fin (n + 1) → Bool) k) = Fin.cons false (fun k => !t k) := by
            funext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp
          rw [this] at h; simp [h]
      right_inv := fun E => by ext t; simp }
  rw [Nat.card_congr ((Equiv.subtypeEquivRight key).trans e)]
  simp [Nat.card_eq_fintype_card]

end Cascade.Observation.Calibration.CarryOver.Mirror
