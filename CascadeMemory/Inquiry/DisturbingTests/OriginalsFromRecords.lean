import CascadeMemory.Inquiry.DisturbingTests.DatedGrounds

/-!
# What a record says of originals that are not states

Tests are performed on something that starts in a state `x`, and `K` relates originals `f` to starting states. The
tests leave the originals related by `K` to some starting state that gives the readings (`mem_foldl_step_iff`), so they
settle a function of the original exactly when it is constant on these (`original_target_determined_iff`). The relation
left by the tests can forget the starting state (`starting_state_needed`).

With states as originals, the record and the current state together give the original exactly when the composite effect
is one-to-one on the originals that give the readings (`original_of_current_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.DisturbingSteps

open scoped SetRel

variable {F E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

theorem mem_foldl_step_iff (es : List (E × Y)) (K : SetRel F X) (f : F) (x' : X) :
    (f, x') ∈ es.foldl (fun K e => GroundStep.step (r e.1) (T e.1) e.2 K) K ↔
      ∃ x, (f, x) ∈ K ∧ reads r T (es.map Prod.fst) x = es.map Prod.snd ∧ x' = eff T (es.map Prod.fst) x := by
  induction es generalizing K with
  | nil => simp [reads, AdaptivePlans.Model.run, AdaptivePlans.preset, eff, AdaptivePlans.Model.final]
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    simp [GroundStep.step, reads, AdaptivePlans.Model.run, AdaptivePlans.preset, eff,
      AdaptivePlans.Model.final, and_assoc]

theorem original_target_determined_iff (es : List (E × Y)) (K : SetRel F X) (g : F → Z) :
    (∀ p ∈ es.foldl (fun K e => GroundStep.step (r e.1) (T e.1) e.2 K) K,
      ∀ q ∈ es.foldl (fun K e => GroundStep.step (r e.1) (T e.1) e.2 K) K, g p.1 = g q.1) ↔
    ∀ f x f' x', (f, x) ∈ K → (f', x') ∈ K → reads r T (es.map Prod.fst) x = es.map Prod.snd →
      reads r T (es.map Prod.fst) x' = es.map Prod.snd → g f = g f' := by
  simp only [Prod.forall, mem_foldl_step_iff]
  exact ⟨fun h f x f' x' hx hx' hr hr' => h f _ ⟨x, hx, hr, rfl⟩ f' _ ⟨x', hx', hr', rfl⟩,
    fun h f _ ⟨x, hx, hr, _⟩ f' _ ⟨x', hx', hr', _⟩ => h f x f' x' hx hx' hr hr'⟩

theorem starting_state_needed : ¬ ∃ φ : Set (Unit × Bool) → Bool,
    ∀ x, φ (GroundStep.step (fun _ => false) (fun _ => false) false {((), x)}) = x := by
  rintro ⟨φ, h⟩
  have := (h true).symm.trans ((congrArg φ (by ext; simp [GroundStep.step])).trans (h false))
  contradiction

theorem original_of_current_iff (es : List (E × Y)) :
    (∀ p ∈ run r T es diag, ∀ q ∈ run r T es diag, p.2 = q.2 → p.1 = q.1) ↔
      Set.InjOn (eff T (es.map Prod.fst)) {x | reads r T (es.map Prod.fst) x = es.map Prod.snd} := by
  simp only [Prod.forall, mem_run_diag_iff]
  exact ⟨fun h a ha b hb => h a _ ⟨ha, rfl⟩ b _ ⟨hb, rfl⟩,
    fun h a _ ⟨ha, hx⟩ b _ ⟨hb, hy⟩ e => h ha hb (hx.symm.trans (e.trans hy))⟩

end Cascade.Inquiry.DisturbingTests.DisturbingSteps
