import CascadeMemory.Inquiry.CommonExperiment.Affine.CommandDichotomies
import CascadeMemory.Inquiry.CommonExperiment.Affine.CheckValves

/-!
# Hidden modes and regimes selected by an inequality

A countable union of flat pieces answers, after each past, countably many commands or all of them, and so do its
iterated predecessors (`Dichotomy.of_countable_union`).  Of the check-valve pairs only the pair of the two one-way laws
has such a union as its obstruction (`CheckValve.obs_countable_union_iff`); the others answer a half-line.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

theorem Dichotomy.of_countable_union {Y κ : Type} [AddCommGroup Y] [Module ℝ Y] [Countable κ] {n : ℕ}
    {Q : κ → Hist Y n → Prop} (hq : ∀ k, Flat (Q k)) :
    Dichotomy Set.Countable n fun r => ∃ k, Q k r := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have e : back Set.univ (fun r => ∃ k, Q k r) = fun h => ∃ k, back Set.univ (Q k) h :=
      funext fun h => propext (back_union wide_univ_of_countable Q hq h)
    refine ⟨fun h => ?_, e ▸ ih fun k => flat_back (hq k)⟩
    by_cases H : ∃ k, back Set.univ (Q k) h
    · exact .inr (e ▸ H)
    · refine .inl ((Set.countable_iUnion fun k =>
        (((hq k).dichotomy.1 h).resolve_right fun hk => H ⟨k, hk⟩).countable).mono ?_)
      rintro u ⟨y, k, hy⟩
      exact Set.mem_iUnion.2 ⟨k, y, hy⟩

theorem CheckValve.obs_countable_union_iff (p : Pair) :
    (∃ (κ : Type) (_ : Countable κ) (Q : κ → Hist ℝ 1 → Prop), (∀ k, Flat (Q k)) ∧
      obs p = fun r => ∃ k, Q k r) ↔ p = .fwdRev := by
  constructor
  · rintro ⟨κ, _, Q, hq, e⟩
    have := (e ▸ Dichotomy.of_countable_union hq : Dichotomy Set.Countable 1 (obs p)).1 (0 : ℝ)
    cases p with
    | bothFwd =>
      obtain h | h := this
      · have := (h.mono fun u (hu : u ∈ Set.Ici 0) => (⟨u, (obs_bothFwd ..).2 ⟨rfl, rfl, hu⟩⟩ :
          ∃ y, obs .bothFwd ((0 : ℝ), u, y))).le_aleph0
        exact absurd (Cardinal.mk_Ici_real 0 ▸ this) Cardinal.aleph0_lt_continuum.not_ge
      · obtain ⟨y, hy⟩ := h (-1) trivial
        linarith [((obs_bothFwd ..).1 hy).2.2]
    | bothRev =>
      obtain h | h := this
      · have := (h.mono fun u (hu : u ∈ Set.Iic 0) => (⟨u, (obs_bothRev ..).2 ⟨rfl, rfl, hu⟩⟩ :
          ∃ y, obs .bothRev ((0 : ℝ), u, y))).le_aleph0
        exact absurd (Cardinal.mk_Iic_real 0 ▸ this) Cardinal.aleph0_lt_continuum.not_ge
      · obtain ⟨y, hy⟩ := h 1 trivial
        linarith [((obs_bothRev ..).1 hy).2.2]
    | fwdRev => rfl
  · exact fun h => ⟨Unit, inferInstance, fun _ => obs p, fun _ => (flat_obs_iff p).2 h, by simp⟩

end Cascade.Inquiry.CommonExperiment.Affine
