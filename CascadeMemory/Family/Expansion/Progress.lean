import CascadeMemory.Family.Expansion.ConsequentialRefinement
import Cascade.Family

open Cascade.Family.Expansion.Examples.FourPoint (o s)


/-!
# Settling a block, narrowing a cell, separating a pair

`o` splits each cell of `s` into blocks.  A nonempty block that reaches a single answer in a cell with several has a
strictly smaller field than the cell (`positive_progress_field_progress`), but every block's field may shrink while
none reaches a single answer (`Examples.FourAnswers.converse_fails`).  That a narrowed cell gives a separated pair
is `warrant_progress_separates`.  `(s, o)` resolves `q` exactly when every confused pair is separated, and exactly when
every block has at most one answer (`completion_three_coincide`).

In the model of measurement by difference, the readings `(s, o)` take the same values with a shared background as with
independent ones, so no test on them alone tells the two families apart (`Examples.Differential.test_meets_shared`).
-/

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation Cascade.Family

section ProgressGeneral

variable {M B C A : Type}


/-- **Settling a block narrows its cell.**  If the `s`-cell has at least two answers, any nonempty
sub-block with at most one has a strictly smaller field. -/
theorem positive_progress_field_progress {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (b : B) (c : C)
    (hparent : ¬ (Cascade.Answer.Field (restrict Γ fun m => s m = b) q).Subsingleton)
    (_hne : (restrict (restrict Γ fun m => s m = b) fun m => o m = c).Nonempty)
    (hsub : (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Subsingleton) :
    Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q ⊂
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q := by
  refine (Cascade.Family.restrict_field_sub _ _ q).ssubset_of_ne fun h => hparent ?_
  rw [← h]
  exact hsub

/-- **Three forms of completion.** `(s, o)` resolves `q` iff every confused pair is
separated iff every sub-block `{s = b} ∩ {o = c}` has a subsingleton field. -/
theorem completion_three_coincide {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y) ∧
    (Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b c,
      (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Subsingleton) := by
  refine ⟨resolves_pair_iff, ?_⟩
  constructor
  · rintro h b c _ ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, rfl⟩ _ ⟨y, ⟨⟨hy, hys⟩, hyo⟩, rfl⟩
    exact h x hx y hy (show (s x, o x) = (s y, o y) by rw [hxs, hys, hxo, hyo])
  · intro h x hx y hy he
    have hs : s y = s x := (congrArg Prod.fst he).symm
    have ho : o y = o x := (congrArg Prod.snd he).symm
    exact h (s x) (o x) ⟨x, ⟨⟨hx, rfl⟩, rfl⟩, rfl⟩ ⟨y, ⟨⟨hy, hs⟩, ho⟩, rfl⟩

end ProgressGeneral

/-! ### The converse fails: one cell of four points with answers 0,1,2,3, split {0,1} | {2,3}. -/

end Cascade.Family.Expansion.Refinement
namespace Cascade.Family.Expansion.Examples.FourAnswers
open Cascade.Observation Cascade.Family

def q : Fin 4 → Fin 4 := id

theorem mem_sub (c : Bool) (a : Fin 4) :
    a ∈ Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ↔
      o a = c := by
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro h
    exact ⟨a, ⟨⟨trivial, rfl⟩, h⟩, rfl⟩

theorem parent_univ :
    Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨a, ⟨trivial, rfl⟩, rfl⟩

/-- Every sub-block's field shrinks strictly, yet no sub-block's field is a subsingleton. -/
theorem converse_fails :
    (∀ c : Bool,
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q) ∧
    (∀ (b : Unit) (c : Bool),
      ¬ (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Subsingleton) := by
  refine ⟨fun c => ?_, fun b c h => ?_⟩
  · refine (Cascade.Family.restrict_field_sub _ _ q).ssubset_of_ne fun he => ?_
    rw [parent_univ, Set.eq_univ_iff_forall] at he
    cases c
    · have := (mem_sub false 3).1 (he 3)
      exact absurd this (by decide)
    · have := (mem_sub true 0).1 (he 0)
      exact absurd this (by decide)
  · cases b
    cases c
    · have := h ((mem_sub false 0).2 rfl) ((mem_sub false 1).2 rfl)
      exact absurd this (by decide)
    · have := h ((mem_sub true 2).2 rfl) ((mem_sub true 3).2 rfl)
      exact absurd this (by decide)

end Cascade.Family.Expansion.Examples.FourAnswers

/-! ## What the two readings of the difference model cannot test -/

namespace Cascade.Family.Expansion.Examples.Differential
open Cascade.Observation Cascade.Family

/-- Every value of `(s, o)` taken on `Γindep` is taken on `Γshared`. -/
theorem values_indep_in_shared :
    ∀ p ∈ Γindep, ∃ p' ∈ Γshared,
      (Differential.s p', Differential.o p') = (Differential.s p, Differential.o p) := by
  rintro ⟨b₁, b₂, m⟩ -
  refine ⟨(b₁, b₁, b₂ + m - b₁), rfl, ?_⟩
  simp only [Differential.s, Differential.o, Prod.mk.injEq, and_true]
  ring

/-- The two families have the same `(s, o)`-image. -/
theorem image_eq :
    (fun p => (Differential.s p, Differential.o p)) '' Γshared =
      (fun p => (Differential.s p, Differential.o p)) '' Γindep := by
  apply Set.Subset.antisymm
  · exact Set.image_mono (Set.subset_univ _)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', he⟩ := values_indep_in_shared p hp
    exact ⟨p', hp', he⟩

/-- Any test that is a preimage of a set `U` of `(s, o)`-outcomes and meets
`Γindep` also meets `Γshared`: no test built from `(s, o)` alone separates the families. -/
theorem test_meets_shared (U : Set (ℤ × ℤ))
    (h : ((fun p => (Differential.s p, Differential.o p)) ⁻¹' U ∩ Γindep).Nonempty) :
    ((fun p => (Differential.s p, Differential.o p)) ⁻¹' U ∩ Γshared).Nonempty := by
  obtain ⟨p, hpU, hp⟩ := h
  obtain ⟨p', hp', he⟩ := values_indep_in_shared p hp
  refine ⟨p', ?_, hp'⟩
  change (Differential.s p', Differential.o p') ∈ U
  rw [he]
  exact hpU

end Cascade.Family.Expansion.Examples.Differential
