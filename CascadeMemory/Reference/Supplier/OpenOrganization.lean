import Cascade.Reference
import Cascade.Reference.Varying
import Cascade.Reference.Consequences
import CascadeMemory.Reference.Supplier.NoAtoms

/-!
# Organization open within one admissible family

Organization can vary within one admissible family of situations and be constrained jointly with attributes, by a
constraint that mentions a reach atom.  The constraint here says that holder 0 reaches whole 7 exactly when its
attribute 3 is true.  Both answers to "does holder 0 reach whole 7?" are possible over the family
(`org_open`), and under the supplier that has the reach the attribute cannot be false (`coupled`).
-/

open Cascade.Reference.Supplier (noAtoms)

open Cascade Cascade.Reference

namespace Cascade.Reference.Supplier.OpenOrganization

def A1 : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun b Y ℓ => b = 0 ∧ Y = 7 ∧ ℓ = 1⟩
-- constraint: d0 reaches whole 7 within 1 step  iff  attribute 3 of d0 is true
def I : InputA := ⟨1, [[some 0]], [], [], [.or (.and (.reaches (.d 0) 7 1) (.attrIs 3 (.d 0) true))
   (.and (.not (.reaches (.d 0) 7 1)) (.attrIs 3 (.d 0) false))], []⟩
def W (v : Bool) : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => v⟩
def q : Question := ⟨.tt, .reaches (.d 0) 7 1⟩

theorem adm1 : AdmissibleA A1 I (W true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [W, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; left; simp [W, A1, Tm.eval]
  · intro r hr; simp [I] at hr
theorem adm0 : AdmissibleA noAtoms I (W false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases h : d = 0 <;> simp [W, InputA.candOf, I, h]
  · intro d b _ _; rfl
  · intro c hc; simp [I] at hc; subst hc; simp only [fsemA]; right; simp [W, noAtoms, Tm.eval]
  · intro r hr; simp [I] at hr
theorem org_open : PossibleAnsOver {noAtoms, A1} I q .yes ∧ PossibleAnsOver {noAtoms, A1} I q .no := by
  refine ⟨⟨A1, by simp, W true, adm1, ?_⟩, ⟨noAtoms, by simp, W false, adm0, ?_⟩⟩
  · simp [answerOfA, q, fsemA, W, A1, Tm.eval]
  · simp [answerOfA, q, fsemA, W, noAtoms, Tm.eval]
theorem coupled : ¬ AdmissibleA A1 I (W false) := by
  intro h
  have := h.cons _ (List.mem_singleton_self _)
  simp only [fsemA] at this
  simp [W, A1, Tm.eval] at this

end Cascade.Reference.Supplier.OpenOrganization
