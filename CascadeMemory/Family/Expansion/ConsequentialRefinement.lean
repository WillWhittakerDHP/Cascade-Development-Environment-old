import Cascade.Observation
import Mathlib.Tactic

/-!
# Adding an observation to resolve a question

Fix an available observation `s : M → B`, a question `q : M → A` and a further observation `o : M → C`, over a family
`Γ : Set M`.  `Confused Γ s q x y` holds of the pairs of situations that `s` leaves together although their answers
differ.

* `(s, o)` resolves `q` iff `o` separates every confused pair (`resolves_pair_iff`), iff the kernel of `(s, o)` on `Γ`
  lies in that of `(s, q)` (`resolves_pair_iff_kernel_le`), which is the coarsest refinement of the kernel of `s` that
  resolves `q` (`joint_kernel_coarsest`).
* An `o` that factors through `s` on `Γ` separates no confused pair (`presentation_separates_nothing`).
* If an outcome of `o` that occurs in a cell of `s` leaves strictly fewer answers than the cell, then `o` separates a
  confused pair (`warrant_progress_separates`); the converse fails (`Examples.FourPoint.converse_fails`).
* Neither of two completing observations need be a function of the other (`Examples.XorAxis.not_unique`).
* Under restriction of the family, `(s, o)` can turn from not resolving `q` into resolving it while `s` alone does not
  (`Examples.Differential.restriction_makes_needed`), and `o` from needed into unneeded
  (`Examples.Differential.restriction_makes_unneeded`).
-/

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation Cascade.Family

section General

variable {M B C A : Type}

/-! ## 1. Confused pairs -/

/-- `x, y` are **confused** by `s` for `q` on `Γ`: both in the family, same `s`-outcome,
different answers. -/
def Confused (Γ : Set M) (s : M → B) (q : M → A) (x y : M) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ q x ≠ q y

theorem resolves_iff_no_confused {Γ : Set M} {s : M → B} {q : M → A} :
    Resolves Γ s q ↔ ∀ x y, ¬ Confused Γ s q x y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩
    exact hq (h x hx y hy hs)
  · intro h x hx y hy hs
    by_contra hq
    exact h x y ⟨hx, hy, hs, hq⟩

/-! ## 2. Completion -/

theorem resolves_pair_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩ ho
    exact hq (h x hx y hy (Prod.ext hs ho))
  · intro h x hx y hy he
    by_contra hq
    exact h x y ⟨hx, hy, congrArg Prod.fst he, hq⟩ (congrArg Prod.snd he)

theorem resolves_pair_iff_outcomes {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (∀ x y, Confused Γ s q x y → o x ≠ o y) ↔
      ∀ bc : B × C,
        (Cascade.Answer.Field (restrict Γ fun m => (s m, o m) = bc) q).Subsingleton :=
  resolves_pair_iff.symm.trans resolves_iff_outcomes

/-! ## 3. The least refinement -/

theorem resolves_pair_iff_kernel {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, s x = s y → o x = o y → q x = q y := by
  constructor
  · intro h x hx y hy hs ho
    exact h x hx y hy (Prod.ext hs ho)
  · intro h x hx y hy he
    exact h x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem resolves_self_pair (Γ : Set M) (s : M → B) (q : M → A) :
    Resolves Γ (fun m => (s m, q m)) q :=
  fun _ _ _ _ he => congrArg Prod.snd he

theorem resolves_pair_iff_kernel_le {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, (s x, o x) = (s y, o y) → (s x, q x) = (s y, q y) := by
  constructor
  · intro h x hx y hy he
    have h1 : s x = s y := congrArg Prod.fst he
    rw [h1, h x hx y hy he]
  · intro h x hx y hy he
    exact congrArg Prod.snd (h x hx y hy he)

theorem joint_kernel_coarsest {Γ : Set M} {s : M → B} {q : M → A} :
    (∀ x ∈ Γ, ∀ y ∈ Γ, (s x, q x) = (s y, q y) → s x = s y) ∧
    Resolves Γ (fun m => (s m, q m)) q ∧
    ∀ {R : Type} (r : M → R), (∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → s x = s y) → Resolves Γ r q →
      ∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → (s x, q x) = (s y, q y) :=
  ⟨fun _ _ _ _ he => congrArg Prod.fst he, resolves_self_pair Γ s q,
   fun _ hr hq x hx y hy he => Prod.ext (hr x hx y hy he) (hq x hx y hy he)⟩

/-! ## 4. Observations that factor through `s` -/

theorem presentation_separates_nothing {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (f : B → C) (hf : ∀ m ∈ Γ, o m = f (s m)) :
    ∀ x y, Confused Γ s q x y → o x = o y := by
  rintro x y ⟨hx, hy, hs, -⟩
  rw [hf x hx, hf y hy, hs]

theorem presentation_resolves_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (f : B → C) (hf : ∀ m ∈ Γ, o m = f (s m)) :
    Resolves Γ (fun m => (s m, o m)) q ↔ Resolves Γ s q := by
  rw [resolves_pair_iff, resolves_iff_no_confused]
  constructor
  · intro h x y hc
    exact h x y hc (presentation_separates_nothing f hf x y hc)
  · intro h x y hc
    exact absurd hc (h x y)

/-! ## 5. Narrowing a cell separates a confused pair -/

theorem warrant_progress_separates {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (b : B) (c : C)
    (hne : (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Nonempty)
    (hlt : Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q ⊂
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q) :
    ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  obtain ⟨_, ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, rfl⟩⟩ := hne
  obtain ⟨a, ⟨y, ⟨hy, hys⟩, rfl⟩, hya⟩ := Set.exists_of_ssubset hlt
  have hyo : o y ≠ c := fun h => hya ⟨y, ⟨⟨hy, hys⟩, h⟩, rfl⟩
  refine ⟨x, y, ⟨hx, hy, hxs.trans hys.symm, fun h => hya ?_⟩, fun h => hyo (h ▸ hxo)⟩
  exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, h⟩

theorem field_sub_eq_of_cover {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (b : B) (c : C)
    (h : ∀ y ∈ Γ, s y = b → ∃ x ∈ Γ, s x = b ∧ o x = c ∧ q x = q y) :
    Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q =
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨⟨hx, hxs⟩, -⟩, rfl⟩
    exact ⟨x, ⟨hx, hxs⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    obtain ⟨x, hx, hxs, hxo, hq⟩ := h y hy hys
    exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, hq⟩

end General

/-! ### 5'. The converse fails: one `s`-cell of four points with answers 0,1,0,1;
`o` splits it into points {0,1} (answers 0,1) and {2,3} (answers 0,1). -/

end Cascade.Family.Expansion.Refinement
namespace Cascade.Family.Expansion.Examples.FourPoint
open Cascade.Observation Cascade.Family

def s : Fin 4 → Unit := fun _ => ()
def q : Fin 4 → Bool := fun m => decide (m.val % 2 = 1)
def o : Fin 4 → Bool := fun m => decide (2 ≤ m.val)

theorem cover : ∀ c : Bool, ∀ y : Fin 4, ∃ x : Fin 4, o x = c ∧ q x = q y := by decide

theorem converse_fails :
    (∃ x y, Refinement.Confused Set.univ s q x y ∧ o x ≠ o y) ∧
    ¬ ∃ (b : Unit) (c : Bool),
      (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Nonempty ∧
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = b) q := by
  refine ⟨⟨0, 3, ⟨trivial, trivial, rfl, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨b, c, -, hlt⟩
  rw [Refinement.field_sub_eq_of_cover b c (fun y _ _ => by
      obtain ⟨x, hxo, hxq⟩ := cover c y
      exact ⟨x, trivial, rfl, hxo, hxq⟩)] at hlt
  exact hlt.ne rfl

end Cascade.Family.Expansion.Examples.FourPoint

/-! ## 6. The completing observation is not unique -/

namespace Cascade.Family.Expansion.Examples.XorAxis
open Cascade.Observation Cascade.Family

def s : Bool × Bool → Bool := Prod.fst
def q : Bool × Bool → Bool := fun m => xor m.1 m.2
def o₁ : Bool × Bool → Bool := Prod.snd

/-! Two axes complete `s`: the second coordinate `o₁`, and the question `q` itself (the xor of the
two coordinates), which always does (`Refinement.resolves_self_pair`).  Neither is a function of the other. -/

theorem completes₁ : Resolves Set.univ (fun m => (s m, o₁ m)) q := by
  rintro ⟨a, b⟩ - ⟨c, d⟩ - h
  simp only [s, o₁, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem q_not_through_o₁ : ¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, false)
  simp only [o₁, q] at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

theorem o₁_not_through_q : ¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, true)
  simp only [o₁, q] at h1 h2
  rw [show xor true true = xor false false from rfl, ← h1] at h2
  exact absurd h2 (by decide)

theorem not_constant {C : Type} (c : C) : ¬ Resolves Set.univ (fun m => (s m, c)) q := by
  intro h
  have := h (false, false) trivial (false, true) trivial rfl
  exact absurd this (by decide)

theorem joint_kernels_equal (x y : Bool × Bool) :
    ((s x, o₁ x) = (s y, o₁ y) ↔ (s x, q x) = (s y, q y)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem not_unique :
    Resolves Set.univ (fun m => (s m, o₁ m)) q ∧ Resolves Set.univ (fun m => (s m, q m)) q ∧
    (¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m)) ∧ (¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m)) ∧
    (∀ (C : Type) (c : C), ¬ Resolves Set.univ (fun m => (s m, c)) q) :=
  ⟨completes₁, Refinement.resolves_self_pair Set.univ s q, q_not_through_o₁, o₁_not_through_q,
    fun _ c => not_constant c⟩

end Cascade.Family.Expansion.Examples.XorAxis

/-! ## 7. Dependence on the family

Situations `(b₁, b₂, m) : ℤ × ℤ × ℤ`; sample reading `s = b₂ + m`; control reading `o = b₁`;
question `q = m`. -/

namespace Cascade.Family.Expansion.Examples.Differential
open Cascade.Observation Cascade.Family

abbrev Sit := ℤ × ℤ × ℤ

def s : Sit → ℤ := fun p => p.2.1 + p.2.2
def o : Sit → ℤ := fun p => p.1
def q : Sit → ℤ := fun p => p.2.2

/-- Shared background: `b₁ = b₂`. -/
def Γshared : Set Sit := {p | p.1 = p.2.1}
/-- Independent backgrounds. -/
def Γindep : Set Sit := Set.univ

theorem shared_completes : Resolves Γshared (fun p => (s p, o p)) q := by
  rw [Refinement.resolves_pair_iff_kernel]
  rintro ⟨a, b, m⟩ hx ⟨a', b', m'⟩ hy hs ho
  simp only [Γshared, Set.mem_ofPred_eq] at hx hy
  simp only [s, o, q] at hs ho ⊢
  omega

theorem shared_s_alone_fails : ¬ Resolves Γshared s q := by
  intro h
  have := h (0, 0, 0) rfl (1, 1, -1) rfl (by decide)
  exact absurd this (by decide)

theorem indep_fails : ¬ Resolves Γindep (fun p => (s p, o p)) q := by
  intro h
  have := h (0, 0, 0) trivial (0, 1, -1) trivial (by decide)
  exact absurd this (by decide)

theorem control_alone_fails : ¬ Resolves Γshared o q := by
  intro h
  have := h (0, 0, 0) rfl (0, 0, 1) rfl rfl
  exact absurd this (by decide)

end Cascade.Family.Expansion.Examples.Differential
namespace Cascade.Family.Expansion.Refinement
open Cascade.Observation Cascade.Family

/-! ## 8. Restriction

On a subfamily there are no new confused pairs, so completion and any other resolution survive there
(`Cascade.Reference.Kinds.DegreesOfFreedom.resolves_antitone`), and an observation that separates none on the family
separates none on the subfamily. -/

section Restriction

variable {M B C A : Type}

theorem confused_mono {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {s : M → B} {q : M → A} {x y : M}
    (hc : Confused Γ' s q x y) : Confused Γ s q x y :=
  ⟨h hc.1, h hc.2.1, hc.2.2⟩

end Restriction

end Cascade.Family.Expansion.Refinement
namespace Cascade.Family.Expansion.Examples.Differential
open Cascade.Observation Cascade.Family

theorem restriction_makes_needed :
    Γshared ⊆ Γindep ∧ ¬ Resolves Γindep (fun p => (s p, o p)) q ∧
    Resolves Γshared (fun p => (s p, o p)) q ∧ ¬ Resolves Γshared s q :=
  ⟨Set.subset_univ _, indep_fails, shared_completes, shared_s_alone_fails⟩

/-- A further restriction: shared background fixed at `0`. -/
def Γzero : Set Sit := {p | p.1 = p.2.1 ∧ p.2.1 = 0}

theorem restriction_makes_unneeded :
    Γzero ⊆ Γshared ∧ ¬ Resolves Γshared s q ∧ Resolves Γshared (fun p => (s p, o p)) q ∧
    Resolves Γzero s q := by
  refine ⟨fun p hp => hp.1, shared_s_alone_fails, shared_completes, ?_⟩
  rintro ⟨a, b, m⟩ ⟨-, hb⟩ ⟨a', b', m'⟩ ⟨-, hb'⟩ hs
  simp only at hb hb'
  simp only [s, q] at hs ⊢
  omega

end Cascade.Family.Expansion.Examples.Differential
