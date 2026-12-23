import CascadeMemory.Organization.Correspondence.Wholes

/-!
# A grain that varies with the alternative

If each alternative `ω` has its own grain map `π ω`, a coarse answer can be open although every fine fact is fixed
(`fixed_facts_open_answers`).  Equality of fine subjects alone then gives no equality of coarse answers: if two coarse
values are possible, every choice of grains is stable exactly when the subject already separates the alternatives
(`forall_grain_resolves_iff`).  So the premise that
the grains agree at the common subject is the conclusion itself and needs its own warrant.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes

theorem forall_grain_resolves_iff {Ω X Y : Type} [Nontrivial Y] {Γ : Set Ω} {s : Ω → X} :
    (∀ π : Ω → X → Y, Cascade.Observation.Resolves Γ s fun ω => π ω (s ω)) ↔ Set.InjOn s Γ := by
  classical
  refine ⟨fun h a ha b hb hab => ?_, fun h π a ha b hb hab => by rw [h ha hb hab]⟩
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  by_contra hn
  exact hyz (by simpa [Ne.symm hn] using h (fun ω _ => if ω = a then y else z) a ha b hb hab)

/-- Bodies are pairs of components, the same in both alternatives, and the grain reads the first component in one and
the second in the other.  In turn: the role of one body is open; two bodies have different roles in each alternative and
swap them; two different bodies are the same assembly under one convention and not under the other. -/
theorem fixed_facts_open_answers : let π : Bool → Bool × Bool → Bool := fun ω x => cond ω x.2 x.1
    π false (false, true) ≠ π true (false, true) ∧
      ((∀ ω, π ω (false, true) ≠ π ω (true, false)) ∧ ∀ ω, π (!ω) (false, true) = π ω (true, false)) ∧
      (π false (false, false) = π false (false, true) ∧ π true (false, false) ≠ π true (false, true)) := by
  decide

end Cascade.Organization.Correspondence.Wholes
