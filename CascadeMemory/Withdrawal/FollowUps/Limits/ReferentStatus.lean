import CascadeMemory.Withdrawal.FollowUps.ReferentForm

/-!
# The three valves without a withdrawal

`Examples.ThreeValves.followup_not_function_of_warrant_and_own_bits` needs no withdrawal: already on the single family
`Γ_W` the verdict is not a function of the family, its warranted set and the reply's own warrant
(`static_not_function`). It is a function of the referent's warrant and exclusion (`Referent.referent_yes_iff`,
`Referent.referent_no_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Limits

open _root_.Organization.Incidence Cascade.Support FollowUps.Referent Examples.ThreeValves

theorem static_not_function :
    ¬ ∃ F : Set St → Set V → Prop → Prop × Prop,
      ∀ a ∈ up R (Γ W), verdict (Q a) (Γ W) = F (Γ W) (up R (Γ W)) (a ∈ up R (Γ W)) := by
  rintro ⟨F, hF⟩
  obtain ⟨⟨-, hA'⟩, ⟨-, hB'⟩, -, -, hyA, hnB, -⟩ := separation
  have h1 := hF _ hA'
  have h2 := hF _ hB'
  rw [eq_true hA'] at h1
  rw [eq_true hB'] at h2
  exact hnB (cast (congrArg Prod.fst (h1.trans h2.symm)) hyA)

end Cascade.Withdrawal.FollowUps.Limits
