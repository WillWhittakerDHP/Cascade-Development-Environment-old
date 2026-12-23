import CascadeMemory.Inquiry.CommonExperiment.Affine.SaturationMenus
import Mathlib

/-!
# How many settings a family of flat obstructions needs

A menu is wide for a family exactly when it has more settings than the family has members, and wide menus are
the only ones on which every such family of separately avoidable flat obstructions combines.  With all real
commands this covers exactly the families smaller than the continuum; for a single obstruction it
says that flat obstructions stay avoidable on any menu of two settings.  A half-line of admissible commands
can make a convex pair inseparable, and for obstructions cut out by inequalities no count of them or of the
inequalities bounds the menu (`saturation_menu_card`).
-/

set_option autoImplicit false

open Cardinal

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {ι : Type} {S : Set ℝ}

theorem wide_iff : Wide ι S ↔ #ι < #S := by
  rw [← not_iff_not, not_lt]
  constructor
  · intro h
    simp only [Wide, not_forall, not_exists, not_and, not_not] at h
    obtain ⟨f, hf⟩ := h
    exact (mk_le_mk_of_subset fun u hu => (hf u hu).imp fun _ => Eq.symm).trans mk_range_le
  · rintro ⟨e⟩ h
    obtain ⟨u, hu, free⟩ := h (Function.extend e Subtype.val 0)
    exact free (e ⟨u, hu⟩) (e.injective.extend_apply Subtype.val 0 ⟨u, hu⟩).symm

theorem wide_iff_common_plan : Wide ι S ↔ ∀ P : ι → Hist ℝ 1 → Prop,
    (∀ i, Flat (P i)) → (∀ i, Avoids Set.univ (P i)) → Avoids S fun r => ∃ i, P i r := by
  refine ⟨fun hs P hp => (common_plan hs P hp).2, fun H f => ?_⟩
  -- the obstruction `i` answers the command `f i` only
  suffices Avoids S fun r : Hist ℝ 1 => ∃ i, r.2.1 = f i by
    obtain ⟨p, hp⟩ := this
    exact ⟨_, (p.2 (0 : ℝ)).2, fun i hi => hp ((0 : ℝ), _, 0) ⟨trivial, rfl⟩ ⟨i, hi⟩⟩
  refine H (fun i r => r.2.1 = f i) (fun i => ?_) fun i => ?_
  · rintro ⟨z, u, y⟩ ⟨z', u', y'⟩ (rfl : u = f i) (rfl : u' = f i) t
    change (1 - t) * f i + t * f i = f i
    ring
  · refine ⟨((), fun _ => ⟨f i + 1, trivial⟩), ?_⟩
    rintro ⟨z, u, y⟩ ⟨-, hu⟩ (h : u = f i)
    change u = f i + 1 at hu
    linarith

/-- Though `obs_avoids`: a limit on the admissible commands can make one pair inseparable. -/
theorem CheckValve.bothFwd_not_avoids_Ici : ¬ Avoids (Set.Ici 0) (obs .bothFwd) := by
  rw [avoids_one_iff ⟨0, Set.self_mem_Ici⟩, not_not]
  exact ⟨0, fun u hu => ⟨u, (obs_bothFwd 0 u u).2 ⟨rfl, rfl, hu⟩⟩⟩

end Cascade.Inquiry.CommonExperiment.Affine
