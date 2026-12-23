import CascadeMemory.Settling.Obstructions.Limits
import CascadeMemory.Choice.Transversal.Basic

open Cascade.Choice.Transversal (jointCell)


/-!
# Choice under infinite access: breaking every obstruction is not finite settleability

For any access `A`, finite or not, every joint cell of the tests in `A` (the cases of `Γ` agreeing with `x` on all of
them) is warranted iff every nonempty `A`-inseparable part of `Γ` is warranted: this is
`sufficient_iff_no_obstruction` for the issue `mentionSome R`.  It concerns *joint observation* of all of `A`.

With finite `A`, and some response, it also characterizes finite settleability
(`Cascade.Settling.settleable_iff_no_obstruction`).
With infinite `A` it does not: in the ℕ example (`X = Y = ι = ℕ`, `R` equality, test `i` asks
"is it `i`?") every joint cell of all tests is a singleton, so the condition holds, yet no finite
allowance settles `ℕ` (`Cascade.Settling.Limits.InfiniteFamily.never`).
-/

namespace Cascade.Choice.Transversal.InfiniteAccess

open _root_.Inquiry.Resolution Settling

namespace Examples.Naturals

open Limits.InfiniteFamily

/-- In the ℕ example every joint cell of all tests is the singleton `{x}`. -/
theorem jointCell_eq_singleton (x : ℕ) :
    jointCell t Set.univ Set.univ x = {x} := by
  ext x'
  simp only [jointCell, Set.mem_univ, true_and, Set.mem_singleton_iff, forall_const]
  constructor
  · intro h
    have := h x
    simpa [t] using this
  · rintro rfl i; rfl

/-- Hence every joint cell is warranted. -/
theorem jointCell_warranted (x : ℕ) : jointCell t Set.univ Set.univ x ∈ mentionSome R := by
  rw [jointCell_eq_singleton]
  exact ⟨x, fun x' hx' => by simpa [R] using hx'⟩

/-- Every nonempty non-warranted `Δ ⊆ ℕ` is broken by some test. -/
theorem breaks_every_obstruction (Δ : Set ℕ) (hne : Δ.Nonempty) (hno : Δ ∉ mentionSome R) :
    ∃ i, ∃ x ∈ Δ, ∃ x' ∈ Δ, t i x ≠ t i x' := by
  by_contra h
  push_neg at h
  exact hno (no_obstruction Δ hne (fun i _ x hx x' hx' => h i x hx x' hx'))

/-- No finite allowance settles ℕ with all tests. -/
theorem not_finitely_settleable : ¬ ∃ n, Settleable R t Set.univ n (Set.univ : Set ℕ) :=
  fun ⟨n, hn⟩ => never n hn

/-- **Separation.** With `J` = all tests, the chosen tests break every obstruction (equivalently,
every joint cell is warranted), yet no finite allowance settles. -/
theorem separation :
    (∀ Δ ⊆ (Set.univ : Set ℕ), Δ.Nonempty → Inseparable t Set.univ Δ → Δ ∈ mentionSome R) ∧
    (∀ x ∈ (Set.univ : Set ℕ), jointCell t Set.univ Set.univ x ∈ mentionSome R) ∧
    ¬ ∃ n, Settleable R t Set.univ n (Set.univ : Set ℕ) :=
  ⟨fun Δ _ hne hsep => no_obstruction Δ hne hsep,
   fun x _ => jointCell_warranted x,
   not_finitely_settleable⟩

end Examples.Naturals

/-- Consequently the finite-access characterization does not extend to arbitrary access:
there are `R`, `t`, `A`, `Γ` (with `Y` nonempty) where no obstruction exists but no allowance
settles. -/
theorem no_obstruction_not_imp_settleable :
    ¬ ∀ (R : ℕ → ℕ → Prop) (t : ℕ → ℕ → Bool) (A : Set ℕ) (Γ : Set ℕ),
      (∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R) →
        ∃ n, Settleable R t A n Γ :=
  fun h => Examples.Naturals.not_finitely_settleable (h _ _ _ _ Examples.Naturals.separation.1)

end Cascade.Choice.Transversal.InfiniteAccess
