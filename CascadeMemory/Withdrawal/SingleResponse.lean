import CascadeMemory.Withdrawal.Resolution

/-!
# Demands with at most one acceptable response in some situation

If one situation left by the catalogue accepts at most one response, a part of the catalogue resolves the demand only by
warranting the response that the catalogue warrants (`mem_resolving_iff_warrants`).  So if the demand stays resolved
while that response is lost, every situation the catalogue leaves accepts several responses.  `exact_resolution_iff` is
the case of a question with one answer in each situation.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Cascade.Support

theorem mem_resolving_iff_warrants {M A P : Type} {R : M → A → Prop} {base : Set M} {prem : P → M → Prop}
    {C T : Set P} {a : A} (hT : T ⊆ C) (ha : Warrants R base prem a C) {m : M} (hm : m ∈ fam base prem C)
    (h1 : {b | R m b}.Subsingleton) : T ∈ Resolving R base prem ↔ Warrants R base prem a T :=
  ⟨fun ⟨_, hb⟩ => h1 (hb m (fam_anti hT hm)) (ha m hm) ▸ hb, resolving_of_warrants⟩

end Cascade.Withdrawal
