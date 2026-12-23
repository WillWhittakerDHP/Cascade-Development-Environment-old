import CascadeMemory.ChoiceSystem.Viability.FormationComparison
import CascadeMemory.ChoiceSystem.Viability.Robust

/-!
# Formed presents and the four kernels: counterexamples

* `FormedPresents.Counterexamples`: the formed presents of a system include edges into inadmissible targets
  (`formed_into_inadmissible`), and reading all of them together hides a deadlock at one input (`per_input_deadlock`).
* `Counterexamples.Kernels`: a set can have an admissible response to every input in it, as in Cardaliaguet's
  discriminating kernel, and not be invariant under every response, as in Aubin's invariance kernel (`inv_not_aubin`).
  Without finiteness the viability kernel can be strictly smaller than the limit `L (viabChoice T)` of the formed sets
  (`root_formed_not_viab`).
* `Counterexamples.QuantifierSquare.quantifier_square`: the kernel `V (rviabChoice T)` of the pattern `∃ x ∀ s'` can be
  strictly smaller than the viability kernel `V (viabChoice T)`, and in general neither it nor `Inv T` contains the
  other.
-/

set_option autoImplicit false

/-! ## Formed presents -/

namespace Cascade.ChoiceSystem.Viability.FormedPresents.Counterexamples

open Histories.Equivalence

/-- Admissible: only `false`.  One edge, at input `true`, from `false` to the inadmissible `true`. -/
def F : Viability.FormedPresents.Sys Bool Bool := ⟨{false}, fun x i y => x = false ∧ i = true ∧ y = true⟩

theorem formed_into_inadmissible : (false, true, true) ∈ formed F ∧ true ∉ F.adm :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion (h : true = false)⟩

theorem per_input_deadlock :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ∧
      ¬ Cascade.Supply.Conservative F.adm {e | e ∈ formed F ∧ e.2.1 = false} (fun e => e.1) := by
  constructor
  · rw [formed_conservative_iff]
    rintro x hx ⟨-, hd⟩
    have hx' : x = «false» := hx
    subst hx'
    exact hd true true ⟨rfl, rfl, rfl⟩
  · intro h
    have : false ∈ (fun e : Bool × Bool × Bool => e.1) '' {e | e ∈ formed F ∧ e.2.1 = false} := by
      rw [h]; rfl
    obtain ⟨⟨x, i, y⟩, ⟨⟨-, -, hi, -⟩, hi'⟩, -⟩ := this
    simp_all

end Cascade.ChoiceSystem.Viability.FormedPresents.Counterexamples

/-! ## Kernels -/

namespace Cascade.ChoiceSystem.Viability.Counterexamples.Kernels

open FormedPresents
open Predecessor (P iter L V)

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

/-! ## Some input, every response -/

namespace Cascade.ChoiceSystem.Viability.Counterexamples.QuantifierSquare

open FormedPresents
open Predecessor (P V_sub_adm)
open Examples.AdmittedConditions (T₂ inv_strict)

/-- Nature may answer the only input with an inadmissible response. -/
def U : Sys Bool Unit := ⟨{true}, fun s _ _ => s = true⟩
/-! In the second system, `ChoiceSystem.Viability.FormedPresents.Examples.AdmittedConditions.T₂`, one input is a dead
end and the other is safe. -/

theorem U_viab : true ∈ Predecessor.V (viabChoice U) :=
  OrderHom.le_gfp _ ((subset_P_viabChoice_iff U (D := {true})).2
    ⟨le_refl _, fun _ hs => ⟨(), true, hs, rfl⟩⟩) rfl

theorem U_inv : true ∈ Inv U :=
  ⟨{true}, ⟨le_refl _, fun _ hs _ => ⟨true, hs, rfl⟩⟩, rfl⟩

theorem U_not_rviab : true ∉ Predecessor.V (rviabChoice U) := by
  intro hm
  obtain ⟨-, x, -, hall⟩ := (P (rviabChoice U)).map_gfp.ge hm
  have : false ∈ U.adm := V_sub_adm (rviabChoice U) (hall (show U.step true x false from rfl))
  exact absurd this (by simp [U])

theorem T₂_rviab : true ∈ Predecessor.V (rviabChoice T₂) :=
  (P (rviabChoice T₂)).le_gfp (a := {true}) (fun _ hs => ⟨trivial, false, ⟨true, hs, rfl, rfl⟩,
    fun _ h => h.2.2⟩) rfl

theorem quantifier_square :
    (true ∈ Predecessor.V (viabChoice U) ∧ true ∈ Inv U ∧ true ∉ Predecessor.V (rviabChoice U)) ∧
      (true ∈ Predecessor.V (rviabChoice T₂) ∧ true ∉ Inv T₂) :=
  ⟨⟨U_viab, U_inv, U_not_rviab⟩, T₂_rviab, inv_strict.2⟩

end Cascade.ChoiceSystem.Viability.Counterexamples.QuantifierSquare
