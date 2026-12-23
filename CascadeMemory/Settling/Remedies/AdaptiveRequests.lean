import CascadeMemory.Settling.Strategies.Settleability

/-!
# Remedies requested along the way

A policy reads tests, receives requested reports, asks that the case be confined, and finally responds.  It settles a
family iff the policy without its confinements settles the cases that every confinement met on their own route lets
through (`Policy.settles_iff`).  So requesting confinements adaptively excludes no fewer cases than one confinement
made at the start; what adaptive requests can save is reports, which are tests and are chosen by question trees.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {X Y ι O : Type}

/-- A course of inquiry that may ask for remedies.  `ask` is a reading of a test or the receipt of a requested report,
which the indices tell apart; `confine C` has the case confined to `C` from then on. -/
inductive Policy (X ι O Y : Type) where
  | stop : Y → Policy X ι O Y
  | ask : ι → (O → Policy X ι O Y) → Policy X ι O Y
  | confine : Set X → Policy X ι O Y → Policy X ι O Y

namespace Policy

/-- Every branch ends in a response acceptable throughout the cases then live. -/
def settles (R : X → Y → Prop) (t : ι → X → O) : Policy X ι O Y → Set X → Prop
  | .stop y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)
  | .confine C p, Γ => settles R t p (Γ ∩ C)

/-- The same course without its confinements. -/
def strat : Policy X ι O Y → Strat ι O Y
  | .stop y => .stop y
  | .ask i k => .ask i fun o => (k o).strat
  | .confine _ p => p.strat

/-- The cases that every confinement met on their own route lets through. -/
def kept (t : ι → X → O) : Policy X ι O Y → Set X
  | .stop _ => Set.univ
  | .ask i k => {x | x ∈ kept t (k (t i x))}
  | .confine C p => C ∩ kept t p

theorem settles_iff (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (p : Policy X ι O Y) (Γ : Set X), p.settles R t Γ ↔ Settling.settles R t p.strat (Γ ∩ p.kept t)
  | .stop y, Γ => by simp [settles, strat, kept, Settling.settles]
  | .ask i k, Γ => forall_congr' fun o => by
      have : cell t (Γ ∩ {x | x ∈ kept t (k (t i x))}) i o = cell t Γ i o ∩ kept t (k o) := by
        ext x; simp only [cell, Set.mem_inter_iff, Set.mem_setOf_eq]; grind
      exact (settles_iff R t (k o) _).trans (this ▸ Iff.rfl)
  | .confine C p, Γ => by rw [settles, settles_iff R t p, strat, kept, Set.inter_assoc]

end Policy

end Cascade.Settling.Remedies
