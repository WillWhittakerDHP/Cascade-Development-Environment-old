import CascadeMemory.DutyAssignment.Services.WarrantedComparisonLimits
import Mathlib.Logic.Relation

/-!
# What can fix a correspondence before the comparison it serves

A correspondence chosen to make answers agree tests only the partitions
(`Limits.restates_iff_injective_correspondence`).  Grounds that mention no answers can fix one: known images of some
anchors, and operations with which the correspondence has to commute.  Whatever the operations on the other side, at
most one correspondence meets both iff every element is reached from an anchor by the operations
(`anchored_unique_iff`).  Whether that one preserves the answers is then a question of fact.  Other supplied laws can
exclude correspondences as well; no list of admissible grounds is claimed.

In the crossed family each coordinate settles the other, and each is open only because the pair is fixed up to the swap
(`crossed_restates`).  With no coupling the plan leaves the installation open even when it is known
(`Reference.Kinds.SuppliedMeaning.drawing_alone_leaves_installation_open`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open Relation

theorem anchored_unique_iff {ι B : Type} (act : ι → B → B) (S : Set B) :
    (∀ (A : Type) (act' : ι → A → A) (σ τ : B → A), (∀ i b, σ (act i b) = act' i (σ b)) →
      (∀ i b, τ (act i b) = act' i (τ b)) → Set.EqOn σ τ S → σ = τ) ↔
      ∀ b, ∃ a ∈ S, ReflTransGen (fun x y => ∃ i, y = act i x) a b := by
  constructor
  · intro h b
    let R b := ∃ a ∈ S, ReflTransGen (fun x y => ∃ i, y = act i x) a b
    have hR i b : R b → R (act i b) := fun ⟨a, ha, hab⟩ => ⟨a, ha, hab.tail ⟨i, rfl⟩⟩
    have := h (B × Prop) (fun i p => (act i p.1, p.2 ∨ R (act i p.1))) (fun b => (b, True)) (fun b => (b, R b))
      (fun i b => by simp) (fun i b => by simpa using hR i b)
      fun a ha => by simpa using (⟨a, ha, .refl⟩ : R a)
    simpa using congrFun this b
  · intro h A act' σ τ hσ hτ hS
    funext b
    obtain ⟨a, ha, hab⟩ := h b
    induction hab with
    | refl => exact hS ha
    | tail _ hs ih => obtain ⟨i, rfl⟩ := hs; rw [hσ, hτ, ih]

theorem crossed_restates : Cascade.Observation.Restates crossed Prod.fst Prod.snd := by
  simp [Cascade.Observation.Restates, Cascade.Observation.Resolves, crossed]

end Cascade.DutyAssignment.Services.WarrantedComparison
