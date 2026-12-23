import Cascade.Assembly
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import CascadeMemory.Form.Splits.Closure.Basic
import CascadeMemory.Form.Splits.Hull.ProductHull
import CascadeMemory.DutyAssignment.Services.FiniteSeparations
import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import CascadeMemory.Form.Splits.Closure.Groupings

open Cascade.ChoiceSystem.Viability.FormedPresents (InvDomain Sys viabChoice mem_iter_viabChoice_succ_iff
  subset_P_viabChoice_iff exists_step_of_mem_V)
open Cascade.ChoiceSystem.Predecessor (P iter L V)
open Cascade.DutyAssignment.Contribution (Pivotal)
open Cascade.Form.Splits (Agree Local RelSplits Splits SplitsS glue)


/-!
# Limits of splitting, of `CanMatterAt` and of kernels

* **A. Relative splitting.**  The two groupings of `Examples.CorrelatedFamily.no_meet`, along which a criterion splits
  relative to `Γ` though not along their common refinement, are not groupings along which `Γ` splits
  (`Correlated.Γ_not_splits_g₁`, `Correlated.Γ_not_splits_g₂`), as `Cascade.Form.Splits.Closure.relSplits_meet`
  requires.
* **B. Infinitely many coordinates.**  On `ℕ → Bool`, the finitely supported configurations split along every grouping
  with finitely many blocks (`Infinite.splits_of_finite`) and have no finest splitting grouping (`Infinite.no_finest`).
* **C. Conjunctive atoms.**  The series route `¬t ∨ ¬v` and the parity `t ≠ v` do not split as conjunctions of unary
  conditions (`Atoms.route_atom`, `Atoms.parity_atom`).  The route is a disjunction of unary conditions
  (`Atoms.route_compl_splits`), and parity is not (`Atoms.parity_compl_not_splits`).
* **D. `CanMatterAt` and Halpern–Pearl causation.**  On `Γ ∩ C`, `CanMatterAt` depends on the actual configuration only
  through `x i` (`pivotalUnder_reads_only_value`).  In `Cascade.Causation.HalpernPearl.Counterexamples.Redundant`, with
  `x₁ ∨ (x₀ ∧ x₂)` at `(1,1,0)`, `x₀` is `CanMatterAt` (`under`) and not but-for (`not_butfor`), and taking the value of
  a witnessing contingency at `x₁` and the actual values elsewhere gives a configuration outside `C`
  (`no_hp_contingency`).  In the flat Boolean model on the full cube the original definition agrees with `CanMatterAt`
  (`HalpernPearl.origHP_iff_canMatterAt`) and accepts `x₀` (`Examples.IdleRoots.orig`), and the updated one rejects it
  (`Examples.IdleRoots.not_upd`).
* **E. Kernels** (`Cascade.ChoiceSystem.Viability.Counterexamples.Kernels`).  A set can have an admissible response to
  every input in it, as in Cardaliaguet's discriminating kernel, and not be invariant under every response, as in
  Aubin's invariance kernel (`inv_not_aubin`).  Without finiteness the viability kernel can be strictly smaller
  than the limit `L (viabChoice T)` of the formed sets (`root_formed_not_viab`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure.Counterexamples

/-! ## A. Groupings that cut the correlation of the admitted family -/

namespace Correlated

open Examples.CorrelatedFamily (Γ g₁ g₂)

theorem Γ_not_splits_g₁ : ¬ Splits g₁ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₁] at this

theorem Γ_not_splits_g₂ : ¬ Splits g₂ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₂] at this

end Correlated

/-! ## B. Without finitely many coordinates there need be no finest splitting -/

namespace Infinite

abbrev Cfg := ℕ → Bool

/-! `C` is the set of finitely supported configurations, `Form.Splits.Examples.FiniteSupport.C`. -/

open Form.Splits.Examples.FiniteSupport (C)

theorem splits_of_finite {κ : Type} [Finite κ] (blk : ℕ → κ) : Splits blk C := by
  intro y hy
  refine (Set.finite_iUnion hy).subset ?_
  intro i hi
  exact Set.mem_iUnion.2 ⟨blk i, hi⟩

open Classical in
theorem not_splits_of_discrete (r : Setoid ℕ) (hr : ∀ {i j}, r i j → i = j) :
    ¬ SplitsS r C := by
  intro h
  have := h (fun q i => decide (Quotient.mk r i = q)) (by
    intro q
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hi hj
    exact hr (Quotient.exact (hi.trans hj.symm)))
  apply Set.infinite_univ (α := ℕ)
  refine this.subset fun i _ => ?_
  simp [glue]

theorem no_finest : ¬ ∃ r : Setoid ℕ, SplitsS r C ∧ ∀ s : Setoid ℕ, SplitsS s C → r ≤ s := by
  rintro ⟨r, hr, hmin⟩
  apply not_splits_of_discrete r _ hr
  intro i j hij
  let f : ℕ → Bool := fun k => decide (k = i)
  have : Finite (Quotient (Setoid.ker f)) := Finite.of_injective _ (Setoid.kerLift_injective f)
  have hs : SplitsS (Setoid.ker f) C := splits_of_finite _
  have := Setoid.le_def.1 (hmin _ hs) hij
  rw [Setoid.ker_def] at this
  simp only [f, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

end Infinite

/-! ## C. Conjunctive atoms -/

namespace Atoms

open DutyAssignment.Contribution.Examples.OverlappingDisjuncts (Cfg C)

/-! `C` is the series route of two interrupters (`false` = interrupts): "the route is interrupted". -/

/-- Exactly one of the two bits holds. -/
def parity : Set Cfg := {x | x 0 ≠ x 1}

theorem route_atom : ¬ Splits (id : Fin 2 → Fin 2) C := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [C])
  simp [C, glue] at this

theorem parity_atom : ¬ Splits (id : Fin 2 → Fin 2) parity := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

theorem route_compl_splits : Splits (id : Fin 2 → Fin 2) Cᶜ := by
  intro y hy
  have h0 := hy 0
  have h1 := hy 1
  simp only [C, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, Bool.not_eq_false] at h0 h1 ⊢
  exact ⟨h0.1, h1.2⟩

theorem parity_compl_not_splits : ¬ Splits (id : Fin 2 → Fin 2) parityᶜ := by
  intro h
  have := h (fun k => if k = 0 then ![true, true] else ![false, false]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

end Atoms

/-! ## D. `CanMatterAt` and Halpern–Pearl causation -/

section Contribution
variable {ι : Type} {X : ι → Type}


theorem pivotalUnder_reads_only_value {Γ C : Set (∀ i, X i)} {i : ι} {x x' : ∀ i, X i}
    (hx : x ∈ Γ ∩ C) (hx' : x' ∈ Γ ∩ C) (e : x i = x' i) :
    DutyAssignment.Contribution.CanMatterAt Γ C i x ↔ DutyAssignment.Contribution.CanMatterAt Γ C i x' := by
  constructor
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx'.1, hx'.2, w, hw.trans e, hp⟩
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx.1, hx.2, w, hw.trans e.symm, hp⟩

end Contribution

end Cascade.Form.Splits.Closure.Counterexamples
namespace Cascade.Causation.HalpernPearl.Counterexamples.Redundant

abbrev Cfg := Fin 3 → Bool
def Γ : Set Cfg := Set.univ
/-- `x₁ ∨ (x₀ ∧ x₂)`. -/
def C : Set Cfg := {x | x 1 = true ∨ (x 0 = true ∧ x 2 = true)}
/-- The actual configuration: `x₁` holds and `x₀ ∧ x₂` fails. -/
def act : Cfg := ![true, true, false]

theorem under : DutyAssignment.Contribution.CanMatterAt Γ C 0 act := by
  refine ⟨trivial, Or.inl rfl, ![true, false, true], rfl, trivial, Or.inr ⟨rfl, rfl⟩,
    ![false, false, true], trivial, ?_, ?_⟩
  · intro j hj; fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  · simp [C]

theorem not_butfor : ¬ Pivotal Γ C 0 act := by
  rintro ⟨-, -, x', -, hx', hn⟩
  exact hn (Or.inl ((hx' 1 (by decide)).symm))

theorem no_hp_contingency (w : Cfg) (_h0 : w 0 = act 0) (_hw : w ∈ C)
    (hflip : Function.update w 0 false ∉ C) :
    (fun j => if j = 1 then w 1 else act j) ∉ C := by
  have h1 : w 1 = «false» := by
    by_contra h1
    apply hflip
    left; simpa [Function.update] using h1
  simp [C, act, h1]

end Cascade.Causation.HalpernPearl.Counterexamples.Redundant

/-! ## E. Kernels -/

namespace Cascade.ChoiceSystem.Viability.Counterexamples.Kernels


variable {S X : Type} (T : Sys S X)


/-- One admitted condition with an admissible and an inadmissible response. -/
def T₀ : Sys Bool Unit := ⟨{true}, fun _ _ _ => True⟩

theorem inv_not_aubin : InvDomain T₀ {true} ∧ ¬ ∃ D, Viability.FormedPresents.AInvDomain T₀ D ∧ true ∈ D := by
  refine ⟨⟨subset_rfl, fun s hs _ => ⟨true, trivial, rfl⟩⟩, ?_⟩
  rintro ⟨D, hD, ht⟩
  have := hD.1 (hD.2 true ht () false trivial)
  simp [T₀] at this

/-- A root that can choose any countdown length; `some 0` is deadlocked. -/
def stepI : Option ℕ → Unit → Option ℕ → Prop
  | none, _, some _ => True
  | some (n + 1), _, some m => m = n
  | _, _, _ => False

def T₁ : Sys (Option ℕ) Unit := ⟨Set.univ, stepI⟩

theorem some_formed : ∀ k n, k ≤ n → some n ∈ iter (viabChoice T₁) k
  | 0, _, _ => trivial
  | k + 1, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (mem_iter_viabChoice_succ_iff T₁).2
      ⟨trivial, (), some m, rfl, some_formed k m (by omega)⟩

theorem root_formed : ∀ k, (none : Option ℕ) ∈ iter (viabChoice T₁) k
  | 0 => trivial
  | k + 1 => (mem_iter_viabChoice_succ_iff T₁).2
      ⟨trivial, (), some k, trivial, some_formed k k le_rfl⟩

theorem not_viab_some {D : Set (Option ℕ)} (hD : D ⊆ P (viabChoice T₁) D) : ∀ n, some n ∉ D
  | 0, h => by
    obtain ⟨_, s', hs, -⟩ := ((subset_P_viabChoice_iff T₁).1 hD).2 _ h
    cases s' <;> exact hs
  | n + 1, h => by
    obtain ⟨_, s', hs, hs'⟩ := ((subset_P_viabChoice_iff T₁).1 hD).2 _ h
    cases s' with
    | none => exact hs
    | some m => exact not_viab_some hD n (by rw [show n = m from hs.symm]; exact hs')

theorem root_formed_not_viab :
    (none : Option ℕ) ∈ L (viabChoice T₁) ∧ (none : Option ℕ) ∉ V (viabChoice T₁) := by
  refine ⟨Set.mem_iInter.2 root_formed, ?_⟩
  intro hn
  obtain ⟨_, s', hs, hs'⟩ := exists_step_of_mem_V T₁ hn
  cases s' with
  | none => exact hs
  | some m => exact not_viab_some (OrderHom.map_gfp _).ge m hs'

end Cascade.ChoiceSystem.Viability.Counterexamples.Kernels
