import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Settling.Strategies.FreeAccess

/-!
# With finite access, no allowance settles exactly when an obstruction exists

For deterministic non-disturbing tests, a finite accessible set `A` and a nonempty response type,
some allowance settles `Γ` iff every nonempty part of `Γ` that no accessible test can split has a
common acceptable response (`settleable_iff_no_obstruction`); and then `A.card` readings suffice
(`Limits.complete_of_finite_access`).  For infinite `A` an unsettleable family need not contain such a part
(`Limits.InfiniteFamily`).
-/

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X Y ι O : Type}

theorem settleable_iff_no_obstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A : Set ι) Δ → Δ ∈ mentionSome R := by
  constructor
  · rintro ⟨n, hn⟩ Δ hΔ hne hsep
    by_contra hno
    exact not_settleable_of_obstruction R t _ hΔ hne hsep hno n hn
  · intro h
    refine ⟨A.toList.length, FreeAccess.settleable_readAll R t (↑A : Set ι) A.toList
      (fun i hi => Finset.mem_coe.2 (Finset.mem_toList.1 hi)) Γ ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := h {x' | x' ∈ Γ ∧ ∀ i ∈ A.toList, t i x' = t i x}
      (fun x' hx' => hx'.1) ⟨x, hx, fun _ _ => rfl⟩
      (fun i hi a ha b hb => by
        rw [ha.2 i (Finset.mem_toList.2 (Finset.mem_coe.1 hi)),
          hb.2 i (Finset.mem_toList.2 (Finset.mem_coe.1 hi))])
    exact ⟨y, fun x' hx' hag => hy x' ⟨hx', hag⟩⟩

end Cascade.Settling
