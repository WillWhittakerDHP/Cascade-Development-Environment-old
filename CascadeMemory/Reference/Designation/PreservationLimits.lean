import CascadeMemory.Reference.Designation.ContentPreservation

/-!
# What preserved content does not settle

Preserving every yes/no assertion about a handle under one evaluation fixes what it designates exactly when the
admitted worlds separate the candidates (`separates_iff`).  Content preserved while two candidates are known to be
alike can fail once worlds where they differ are readmitted (`withdrawal_ends_preservation`).  The predicate a handle
expresses does not determine the predicate it expresses after a correction of designations
(`no_correction_on_predicates`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation.ContentPreservation

theorem separates_iff {W H C : Type} (Γ : Set W) (v : W → C → Bool) (h : H) :
    (∀ d₀ d₁ : H → C, Preserves Γ v d₀ v d₁ h → d₀ h = d₁ h) ↔
      ∀ c c', (∀ w ∈ Γ, v w c = v w c') → c = c' :=
  ⟨fun H c c' e => H (fun _ => c) (fun _ => c') ((preserves_iff ..).2 e),
    fun hsep d₀ d₁ => (fixed_evaluation Γ v d₀ d₁ h hsep).1⟩

theorem withdrawal_ends_preservation :
    let v : Bool × Bool → Bool → Bool := fun w c => if c then w.1 else w.2
    Preserves {w | w.1 = w.2} v (fun _ : Unit => true) v (fun _ => false) () ∧
      ¬ Preserves Set.univ v (fun _ : Unit => true) v (fun _ => false) () := by
  simp [preserves_iff]

theorem no_correction_on_predicates :
    let v : Unit → Fin 3 → Bool := fun _ c => c = 2
    let f : Fin 3 → Fin 3 := ![2, 1, 2]
    ¬ ∃ F : (Unit → Bool) → Unit → Bool, ∀ c, F (fun w => v w c) = fun w => v w (f c) := by
  rintro v f ⟨F, hF⟩
  exact absurd (congrFun ((hF 0).symm.trans (hF 1)) ()) (by decide)

end Cascade.Reference.Designation.ContentPreservation
