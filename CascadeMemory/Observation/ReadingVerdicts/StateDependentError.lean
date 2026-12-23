import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Family.Expansion.ToleranceCompletion

/-!
# Confusion when the error depends on the state

For any relation between outputs and readings, two outputs are confused when some reading comes from both.  This is a
tolerance on outputs, in general not transitive, and every reading settles a criterion iff the output resolves it up to
that tolerance (`settled_all_iff_resolvesUpTo`).  If the error at one state lies in `A` and at another in `B`, the
difference set `E - E` becomes `B - A`.  For balls the test compares the distance with the sum of the two radii, and for
a relative error `η < 1` of positive outputs it is a bound on their ratio.
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts

open scoped Pointwise

theorem settled_all_iff_resolvesUpTo {X Y W V : Type} {Γ : Set X} {O : X → Y} {R : Y → W → Prop} {f : X → V}
    {C : Set V} : (∀ w, SettledAt Γ (fun x w => R (O x) w) f C w) ↔
      Family.Expansion.Refinement.ResolvesUpTo Γ (fun a b => ∃ w, R a w ∧ R b w) O (fun x => f x ∈ C) := by
  rw [settled_all_iff_no_confusion]
  refine ⟨fun h x hx y hy ⟨w, hxw, hyw⟩ => propext ⟨fun hC => ?_, fun hC => ?_⟩,
    fun h x hx y hy hxC hyC hw => hyC ((h x hx y hy hw).mp hxC)⟩
  · exact by_contra fun hn => h x hx y hy hC hn ⟨w, hxw, hyw⟩
  · exact by_contra fun hn => h y hy x hx hC hn ⟨w, hyw, hxw⟩

theorem confusable_iff_mem_sub {G : Type*} [AddCommGroup G] {A B : Set G} {a b : G} :
    (∃ w, w - a ∈ A ∧ w - b ∈ B) ↔ a - b ∈ B - A := by
  rw [Set.mem_sub]
  exact ⟨fun ⟨w, ha, hb⟩ => ⟨_, hb, _, ha, by abel⟩,
    fun ⟨y, hy, x, hx, h⟩ => ⟨a + x, by simpa using hx, by rwa [add_sub_right_comm, ← h, sub_add_cancel]⟩⟩

theorem confusable_radii_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : G} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : (∃ w, ‖w - a‖ ≤ r ∧ ‖w - b‖ ≤ s) ↔ ‖a - b‖ ≤ r + s := by
  simp only [← dist_eq_norm]
  refine ⟨fun ⟨w, ha, hb⟩ => (dist_triangle_left a b w).trans (add_le_add ha hb), fun h => ?_⟩
  obtain ⟨w, ha, hb⟩ := exists_dist_le_le hr hs (by rwa [add_comm s])
  exact ⟨w, by rwa [dist_comm], hb⟩

theorem confusable_relative_iff {a b η : ℝ} (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ η) (h1 : η < 1) :
    (∃ w, |w - a| ≤ η * |a| ∧ |w - b| ≤ η * |b|) ↔ a / b ≤ (1 + η) / (1 - η) := by
  have := confusable_radii_iff (a := a) (b := b) (mul_nonneg h0 (abs_nonneg a)) (mul_nonneg h0 (abs_nonneg b))
  simp only [Real.norm_eq_abs] at this
  rw [this, abs_of_nonneg (sub_nonneg.2 hab), abs_of_pos hb, abs_of_pos (hb.trans_le hab),
    div_le_div_iff₀ hb (sub_pos.2 h1)]
  constructor <;> intro h <;> linarith

end Cascade.Observation.ReadingVerdicts
