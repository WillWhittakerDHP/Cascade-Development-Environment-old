import CascadeMemory.Support.Relevance.GraftMixing

/-!
# The least determining set when members differ finitely

On a graft-closed family whose members differ pairwise at finitely many coordinates, the single-flip coordinates are the
least determining set of every function (`isLeast_flip`).  No finite set need determine the function.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

theorem isLeast_flip {ι β γ : Type} [DecidableEq ι] {D : Set (ι → β)} (hD : GraftClosed D)
    (hfin : ∀ x ∈ D, ∀ y ∈ D, {i | x i ≠ y i}.Finite) (f : (ι → β) → γ) :
    IsLeast {E | Determines D f E} {i | Flip D f i} := by
  rw [graftClosed_iff_piecewise] at hD
  refine ⟨fun x hx y hy h => ?_, fun E hE i hi => flip_mem_of_determines hE hi⟩
  have key (s : Finset ι) : f x = f (s.piecewise y x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      by_contra hne
      have hf : Flip D f a := ⟨_, hD x hx y hy s, _, hD x hx y hy (insert a s),
        fun j hj => by simp [Finset.piecewise, hj], ih ▸ hne⟩
      refine hne (ih.trans (congrArg f (funext fun j => ?_)))
      by_cases hj : j = a
      · subst hj; simp [ha, h j hf]
      · simp [Finset.piecewise, hj]
  rw [key (hfin x hx y hy).toFinset]
  congr 1; funext i
  by_cases hi : x i = y i <;> simp [Finset.piecewise, hi]

end Cascade.Support.Relevance
