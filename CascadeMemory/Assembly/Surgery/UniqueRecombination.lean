import Cascade.Assembly
import Mathlib.Data.Set.Function

/-!
# Recombination need not be unique

`Cascade.Assembly.Amalg` asks that some member recombine an inside and an outside part, and names none.  In a family
that amalgamates, the recombined member is always unique iff the two parts together tell the members apart.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery

variable {M X Y I : Type} {Γ : Set M}

theorem recombination_unique_iff {S : PreSurgery Γ X Y I} (hA : Amalg S) :
    (∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') →
        ∃! n, n ∈ Γ ∧ S.ins n = S.ins m ∧ S.out n = S.out m') ↔
      Γ.InjOn fun m => (S.ins m, S.out m) := by
  constructor
  · intro h m hm m' hm' e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact (h m hm m hm (S.compat m hm)).unique ⟨hm, rfl, rfl⟩ ⟨hm', e₁.symm, e₂.symm⟩
  · intro h m hm m' hm' e
    obtain ⟨n, hn, h₁, h₂⟩ := hA m hm m' hm' e
    exact ⟨n, ⟨hn, h₁, h₂⟩, fun k ⟨hk, h₁', h₂'⟩ => h hk hn (Prod.ext (h₁'.trans h₁.symm) (h₂'.trans h₂.symm))⟩

end Cascade.Assembly.Surgery
