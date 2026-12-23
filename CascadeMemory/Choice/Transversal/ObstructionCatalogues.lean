import CascadeMemory.Choice.Transversal.MinimalObstructions
import CascadeMemory.Support.Resolution.ObstructionCatalogue

/-!
# Sufficient choices read off the minimal non-resolving states

Over a finite state, tests added to `A` make a sufficient choice exactly when they break every obstruction that `A`
does not separate, for a downward-closed issue that the empty state resolves.  For a mention-some demand with a
response available and an obstruction-complete state, finite or not, the choices excluded by the catalogue of
obstructions, with the premise that a test is constant on the obstruction, are the sufficient ones.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Settling (Inseparable)
open Support.Resolution.ObstructionCatalogue (obsBase)

variable {X ι O : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem sufficient_union_iff_isObstruction {I : Issue X} {A B : Set ι} (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I)
    (hΓ : Γ.Finite) : Sufficient I t (A ∪ B) Γ ↔
      ∀ S ⊆ Γ, IsObstruction I S → Inseparable t A S → ∃ i ∈ B, Breaks t i S := by
  rw [sufficient_union_iff hI]
  constructor
  · intro h S hS hob hA
    exact h S ⟨hS, Set.nonempty_iff_ne_empty.2 fun e => hob.1 (e ▸ h0), hob.1, hA⟩
  · rintro h S ⟨hS, -, hSI, hA⟩
    obtain ⟨T, hT, hob⟩ := exists_obstruction_of_not_mem (hΓ.subset hS) hSI
    obtain ⟨i, hi, hb⟩ := h T (hT.trans hS) hob fun i hi x hx y hy => hA i hi x (hT hx) y (hT hy)
    exact ⟨i, hi, hb.mono hT⟩

theorem constantExcludes_iff_sufficient {Y : Type} [Nonempty Y] {R : X → Y → Prop} (hc : ObsComplete (mentionSome R) Γ) :
    Support.Excludes (obsBase R Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ J ↔
      Sufficient (mentionSome R) t J Γ := by
  rw [Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem, sufficient_iff_no_obstruction (mentionSome_down R)]
  constructor
  · rintro h S ⟨hS, -, hSI, hJ⟩
    obtain ⟨T, hT, hob⟩ := hc S hS hSI
    exact h T ⟨⟨hT.trans hS, hob⟩, fun i hi x hx y hy => hJ i hi x (hT hx) y (hT hy)⟩
  · rintro h S ⟨⟨hS, hob⟩, hJ⟩
    refine h S ⟨hS, Set.nonempty_iff_ne_empty.2 ?_, hob.1, hJ⟩
    rintro rfl
    exact hob.1 ⟨Classical.arbitrary Y, fun _ h => h.elim⟩

end Cascade.Choice.Transversal
