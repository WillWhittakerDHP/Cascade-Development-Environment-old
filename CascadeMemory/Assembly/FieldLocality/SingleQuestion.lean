import CascadeMemory.Assembly.FieldLocality.LocalAmalgamation

open Cascade.Assembly.LocalAmalgamation (FieldEqQ)

/-!
# One question under a fixed pair of evidences

For every question `q` about the inside, the field equation under all inside and outside evidences already forces
amalgamation (`LocalAmalgamation.fieldEqQ_iff_amalg`): point evidences fix the inside part, whatever `q` is.  Under one
fixed pair of evidences amalgamation is not necessary, even for the identity question (`diag_fixed_evidence`).
-/

namespace Cascade.Assembly.FieldLocality
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- With a fixed pair of evidences, amalgamation is not necessary: on the diagonal of
`Bool × Bool` (which does not amalgamate over a one-point interface) the field equation holds
for the identity question under the trivial evidences. -/
theorem diag_fixed_evidence :
    FieldEqQ diagS id (fun _ => True) (fun _ => True) ∧ ¬ Amalg diagS := by
  refine ⟨?_, fun h => diag_not_fieldEq ((fieldEq_iff_amalg diagS).2 h _ _)⟩
  ext b
  constructor
  · rintro ⟨m, ⟨hm, -, -⟩, rfl⟩
    refine Set.mem_iUnion.2 ⟨(), Set.mem_iUnion.2 ⟨⟨m, hm, trivial, rfl⟩, ?_⟩⟩
    exact ⟨m, ⟨hm, trivial, rfl⟩, rfl⟩
  · intro hb
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hb
    obtain ⟨-, m, ⟨hm, -, -⟩, rfl⟩ := Set.mem_iUnion.1 hv
    exact ⟨m, ⟨hm, trivial, trivial⟩, rfl⟩

end Cascade.Assembly.FieldLocality
