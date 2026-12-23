import CascadeMemory.Inquiry.CommonExperiment.Affine.FeedbackCriterion

/-!
# Obstructions that answer few commands or all

Flatness enters `common_plan` only through a dichotomy: after each past an obstruction answers a small set
of commands or all of them, and so do its iterated predecessors.  The dichotomy at the last round is not
inherited by the predecessor, but for convex obstructions "bounded or everything", read off the
compatible records at every round, is.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} {n : ℕ} {S : Set ℝ}

/-- At every round, the commands answerable by the iterated predecessor (`back`) of the obstruction form
a set satisfying `C`, or are all the reals. -/
def Dichotomy (C : Set ℝ → Prop) : (n : ℕ) → (Hist Y n → Prop) → Prop
  | 0, _ => True
  | n + 1, P => (∀ h, C {u | ∃ y, P (h, u, y)} ∨ back Set.univ P h) ∧ Dichotomy C n (back Set.univ P)

/-- `common_plan` for obstructions with the dichotomy, if no choice of one `C`-set for each covers `S`. -/
theorem common_plan_of_dichotomy {ι : Type} {C : Set ℝ → Prop} (hne : S.Nonempty)
    (hS : ∀ A : ι → Set ℝ, (∀ i, C (A i)) → ∃ u ∈ S, ∀ i, u ∉ A i) (P : ι → Hist Y n → Prop)
    (hp : ∀ i, Dichotomy C n (P i)) :
    Avoids S (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) := by
  suffices trapped S n (fun r => ∃ i, P i r) ↔ ∃ i, trapped Set.univ n (P i) by
    simp only [avoids_iff hne, avoids_iff (S := Set.univ) ⟨0, trivial⟩, this, not_exists]
  induction n with
  | zero => exact exists_comm
  | succ n ih =>
    have e : back S (fun r => ∃ i, P i r) = fun h => ∃ i, back Set.univ (P i) h := by
      refine funext fun h => propext ⟨fun H => ?_, fun ⟨i, H⟩ u _ => (H u trivial).imp fun _ h => ⟨i, h⟩⟩
      by_contra hn
      obtain ⟨u, hu, free⟩ := hS _ fun i => ((hp i).1 h).resolve_right fun H => hn ⟨i, H⟩
      obtain ⟨y, i, hy⟩ := H u hu
      exact free i ⟨y, hy⟩
    change trapped S n (back S _) ↔ _
    rw [e]
    exact ih _ fun i => (hp i).2

/-- If each of `m` obstructions answers at most `k` commands or all, more than `m * k` settings suffice. -/
theorem common_plan_of_encard_le {ι : Type} [Fintype ι] {k : ℕ} (hS : (Fintype.card ι * k : ℕ) < S.encard)
    (P : ι → Hist Y n → Prop) (hp : ∀ i, Dichotomy (fun A => A.encard ≤ k) n (P i)) :
    Avoids S (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) := by
  refine common_plan_of_dichotomy (Set.encard_pos.1 (pos_of_gt hS)) (fun A hA => ?_) P hp
  by_contra h
  push Not at h
  have bound (T : Finset ι) : (⋃ i ∈ T, A i).encard ≤ (T.card * k : ℕ) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm, Nat.cast_add]
      exact (Set.encard_union_le _ _).trans (add_le_add (hA i) ih)
  exact hS.not_ge ((Set.encard_le_encard fun u hu => by simpa using h u hu).trans (bound Finset.univ))

/-- Any predicate `Q` is the predecessor of one that answers nothing or everything at the last round. -/
theorem last_round_dichotomy_not_inherited [Nonempty Y] (Q : Hist Y n → Prop) :
    ∃ P : Hist Y (n + 1) → Prop,
      (∀ h, {u | ∃ y, P (h, u, y)} = ∅ ∨ back Set.univ P h) ∧ back Set.univ P = Q := by
  refine ⟨fun r => Q r.1, fun h => ?_, funext fun h => ?_⟩
  · by_cases hQ : Q h
    · exact .inr fun _ _ => ⟨Classical.arbitrary Y, hQ⟩
    · exact .inl (by simp [hQ])
  · simp [back]

variable [AddCommGroup Y] [Module ℝ Y]

theorem Flat.dichotomy {P : Hist Y n → Prop} (hp : Flat P) : Dichotomy Set.Subsingleton n P := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun h => or_iff_not_imp_right.2 fun hn u hu v hv => ?_, ih (flat_back hp)⟩
    by_contra huv
    exact hn (two_commands hp h huv hu hv)

/-- For convex obstructions the dichotomy "bounded or everything" can be read off the compatible records. -/
theorem SegClosed.dichotomy {P : Hist Y n → Prop} (hp : SegClosed P)
    (hb : ∀ k r, Bornology.IsBounded (answered P k r) ∨ answered P k r = Set.univ) :
    Dichotomy Bornology.IsBounded n P := by
  -- `Q` runs through the predecessors and `R` through the projections of `P`
  suffices ∀ Q R : Hist Y n → Prop, (∀ h, Q h → R h) →
      (∀ h k, Q h → R k → Q (blend n (1 / 2) h k)) →
      (∀ k r, Bornology.IsBounded (answered R k r) ∨ answered R k r = Set.univ) →
      Dichotomy Bornology.IsBounded n Q from
    this P P (fun _ => id) (fun h k hh hk => hp h k hh hk _ (by norm_num) (by norm_num)) hb
  clear hb hp P
  induction n with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ n ih =>
    intro Q R sub mid hR
    have half (h k) {u v : ℝ} {y z : Y} (hQ : Q (h, v, y)) (hk : R (k, 2 * u - v, z)) :
        ∃ x, Q (blend n (1 / 2) h k, u, x) := by
      have := mid _ _ hQ hk
      change Q (_, (1 - 1 / 2) * v + 1 / 2 * (2 * u - v), _) at this
      exact ⟨_, by rwa [show (1 - 1 / 2) * v + 1 / 2 * (2 * u - v) = u by ring] at this⟩
    refine ⟨fun h => ?_, ih _ (fun g => ∃ v z, R (g, v, z)) (fun h H => ⟨0, ?_⟩) ?_ fun k h => ?_⟩
    · have := hR (Fin.last n) (h, 0, 0)
      rw [answered_last] at this
      by_cases ne : ∃ u y, Q (h, u, y)
      · obtain ⟨v, z, hv⟩ := ne
        refine this.imp (·.subset fun u ⟨y, hy⟩ => ⟨y, sub _ hy⟩) fun all u _ => ?_
        obtain ⟨x, hx⟩ : 2 * u - v ∈ {u | ∃ y, R (h, u, y)} := all ▸ trivial
        have := half h h hv hx
        rwa [blend_self] at this
      · push Not at ne
        exact .inl (by simp [ne])
    · exact (H 0 trivial).imp fun _ => sub _
    · rintro h k H ⟨v, z, hk⟩ u -
      obtain ⟨y, hy⟩ := H (2 * u - v) trivial
      exact half h k hy (by rwa [sub_sub_cancel])
    · have := hR k.castSucc (h, 0, 0)
      rwa [answered_castSucc] at this

/-- Finitely many convex obstructions combine if, at every round and past, the commands of each one's
compatible records are bounded or arbitrary. The check valves (`CheckValve.not_avoids_union`) answer
half-lines. -/
theorem common_plan_of_segClosed {ι : Type} [Finite ι] (P : ι → Hist Y n → Prop)
    (hp : ∀ i, SegClosed (P i))
    (hb : ∀ i k r, Bornology.IsBounded (answered (P i) k r) ∨ answered (P i) k r = Set.univ) :
    Avoids Set.univ (fun r => ∃ i, P i r) ↔ ∀ i, Avoids Set.univ (P i) := by
  refine common_plan_of_dichotomy ⟨0, trivial⟩ (fun A hA => ?_) P fun i => (hp i).dichotomy (hb i)
  by_contra h
  push Not at h
  refine NormedSpace.unbounded_univ ℝ ℝ (((Bornology.isBounded_iUnion).2 hA).subset fun u _ => ?_)
  simpa using h u trivial

end Cascade.Inquiry.CommonExperiment.Affine
