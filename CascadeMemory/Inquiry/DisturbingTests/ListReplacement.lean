import CascadeMemory.Inquiry.DisturbingTests.DestructiveSettlingLimits
import CascadeMemory.Inquiry.DisturbingTests.PerformedTests

/-!
# When lists replace strategies on a family

Four conditions on a family `F`, each implying the next: one list refines every list on `F`; every strategy is refined
by some list; every target that a strategy settles, a list settles; the same for two-valued targets. The first implies
the second by `refines_of_greatest`, and the second and third are equivalent (`forall_refines_iff`). The second does
not imply the first (`Modes.exists_list_refines`, `Modes.no_greatest_list`), nor the fourth the third
(`Five.boolean_not_all`). So a strategy that gains on all lists requires that no list be greatest, and with finitely
many states there are then two maximal lists neither of which refines the other (`exists_maximal_pair`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open DestructiveSettling (FinestPlan.Tree FinestPlan.tr FinestPlan.run FinestPlan.run_eq_of_tr_eq)

namespace AdaptivePlans

variable {X E Y : Type}

/-- A strategy of `DestructiveSettling.FinestPlan` as one of those used here. -/
def ofPlan : FinestPlan.Tree E Y → Tree E Y
  | .leaf => .stop
  | .node e k => .ask e fun y => ofPlan (k y)

/-- The inverse of `ofPlan`. -/
def toPlan : Tree E Y → FinestPlan.Tree E Y
  | .stop => .leaf
  | .ask e k => .node e fun y => toPlan (k y)

/-- The two kinds of strategies correspond one to one, with the same transcripts (`Model.run_treeEquiv`). -/
def treeEquiv : FinestPlan.Tree E Y ≃ Tree E Y where
  toFun := ofPlan
  invFun := toPlan
  left_inv t := by induction t with | leaf => rfl | node e k ih => exact congrArg _ (funext ih)
  right_inv t := by induction t with | stop => rfl | ask e k ih => exact congrArg _ (funext ih)

namespace Model
variable (M : Model X E Y) (F : X → Prop)

theorem tr_eq_run (w : List E) (x : X) : FinestPlan.tr M.read M.effect w x = M.run (preset w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact congrArg _ (ih _)

theorem run_treeEquiv (t : FinestPlan.Tree E Y) (x : X) :
    M.run (treeEquiv t) x = FinestPlan.run M.read M.effect t x := by
  induction t generalizing x with
  | leaf => rfl
  | node e k ih => exact congrArg _ (ih _ _)

/-- On the family `F`, `t` tells apart whatever `t'` does. -/
def Refines (t t' : Tree E Y) : Prop := ∀ x x', F x → F x' → M.run t x = M.run t x' → M.run t' x = M.run t' x'

variable {M F}

theorem refines_of_greatest {w : List E} (h : ∀ w', M.Refines F (preset w) (preset w')) (t : Tree E Y) :
    M.Refines F (preset w) t := fun x x' hx hx' he => by
  rw [← treeEquiv.apply_symm_apply t, run_treeEquiv, run_treeEquiv]
  exact FinestPlan.run_eq_of_tr_eq _ _ _ _ _ fun w' => by simpa only [tr_eq_run] using h w' x x' hx hx' he

theorem forall_refines_iff : (∀ t, ∃ w, M.Refines F (preset w) t) ↔
    ∀ (Z : Type) (q : X → Z), M.adaptive (disagreements F q) → M.fixed (disagreements F q) := by
  refine ⟨fun h Z q ⟨t, ht⟩ => ?_, fun h t => ?_⟩
  · obtain ⟨w, hw⟩ := h t
    exact ⟨w, fun x x' hd he => ht x x' hd (hw x x' hd.1 hd.2.1 he)⟩
  · obtain ⟨w, hw⟩ := h _ (M.run t) ⟨t, fun _ _ hd => hd.2.2⟩
    exact ⟨w, fun x x' hx hx' he => by_contra fun hn => hw x x' ⟨hx, hx', hn⟩ he⟩

theorem exists_maximal_pair [Finite X] (h : ¬ ∃ w, ∀ w', M.Refines F (preset w) (preset w')) :
    ∃ w₁ w₂, (∀ w, M.Refines F (preset w) (preset w₁) → M.Refines F (preset w₁) (preset w)) ∧
      (∀ w, M.Refines F (preset w) (preset w₂) → M.Refines F (preset w₂) (preset w)) ∧
      ¬ M.Refines F (preset w₁) (preset w₂) ∧ ¬ M.Refines F (preset w₂) (preset w₁) := by
  let P (w : List E) : Set (X × X) := {p | F p.1 ∧ F p.2 ∧ M.run (preset w) p.1 = M.run (preset w) p.2}
  have hP (w w') : M.Refines F (preset w) (preset w') ↔ P w ⊆ P w' :=
    ⟨fun h _ hp => ⟨hp.1, hp.2.1, h _ _ hp.1 hp.2.1 hp.2.2⟩, fun h x x' hx hx' he => (h (a := (x, x')) ⟨hx, hx', he⟩).2.2⟩
  simp only [hP] at h ⊢
  have key (w) : ∃ w₁, P w₁ ⊆ P w ∧ ∀ w', P w' ⊆ P w₁ → P w₁ ⊆ P w' := by
    obtain ⟨_, hle, ⟨w₁, rfl⟩, hm⟩ := (Set.toFinite (Set.range P)).exists_le_minimal ⟨w, rfl⟩
    exact ⟨w₁, hle, fun w' hw' => hm ⟨w', rfl⟩ hw'⟩
  push Not at h
  obtain ⟨w₁, -, h₁⟩ := key []
  obtain ⟨w', hw'⟩ := h w₁
  obtain ⟨w₂, hle, h₂⟩ := key w'
  have h₁₂ : ¬ P w₁ ⊆ P w₂ := fun hs => hw' (hs.trans hle)
  exact ⟨w₁, w₂, h₁, h₂, h₁₂, fun hs => h₁₂ (h₁ _ hs)⟩

end Model
end AdaptivePlans
end Cascade.Inquiry.DisturbingTests
