import CascadeMemory.Choice.Transversal.MinimalObstructions
import CascadeMemory.Support.Resolution.ObstructionCatalogue
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# Sufficient choices read off the minimal non-resolving states

One cell of a downward-closed issue resolves exactly when every non-resolving part of it has a point off the cell
(`cell_mem_iff`); no finiteness is needed.

Over a finite state, tests added to `A` make a sufficient choice exactly when they break every obstruction that `A`
does not separate, for a downward-closed issue that the empty state resolves
(`sufficient_union_iff_isObstruction`).  These are the minimal obstructions left by `A`
(`minimal_obstruction_iff`), so this is `sufficient_union_iff_minimal` read with minimality of non-resolution alone.
With finite access, some allowance then settles with the added tests exactly when they break those obstructions
(`exists_settleable_union_iff_isObstruction`).

Over finitely many situations, "every cell of the joint outcome resolves" is equivalent to "every obstruction is
broken" exactly when the empty state resolves or some joint outcome exists (`cells_iff_hits_minimal_iff`); each test
has its own type of outcomes, so one test without outcomes already rules out a joint outcome.  The equivalence fails
for one test with no outcomes at all on an empty set of situations and the empty issue: there are no cells, while
the empty state is an unbroken obstruction (`cells_iff_hits_minimal_needs_outcome`).

For a mention-some demand with a response available, a sufficient choice is excluded by the catalogue of obstructions
with the premise that a test is constant on the obstruction (`constantExcludes_of_sufficient`), with no further
hypothesis.  For an obstruction-complete state, finite or not, the excluded choices are exactly the sufficient ones
(`constantExcludes_iff_sufficient`), and the supports within `C` are the inclusion-minimal sufficient subsets of `C`
(`constantSupport_iff`).  A single-valued demand makes every state obstruction-complete
(`Support.Resolution.ObstructionCatalogue.graph_obsComplete`); with coordinates as tests this is
`Support.Resolution.Limits.ObstructionCatalogue.agreeExcludes_iff_determines`.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Settling (Inseparable)
open Support.Resolution.ObstructionCatalogue (obsBase)

variable {X ι O : Type} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem cell_mem_iff {I : Issue X} (hI : DownClosed I) (G : Set X) (c : ι → O) :
    G ∩ {x | ∀ i ∈ J, t i x = c i} ∈ I ↔ ∀ S ⊆ G, S ∉ I → ∃ x ∈ S, ∃ i ∈ J, t i x ≠ c i := by
  refine ⟨fun h S hS hn => ?_, fun h => by_contra fun hn => ?_⟩
  · by_contra hc
    push Not at hc
    exact hn (hI (G ∩ {x | ∀ i ∈ J, t i x = c i}) S (fun x hx => ⟨hS hx, hc x hx⟩) h)
  · obtain ⟨x, hx, i, hi, hne⟩ := h _ Set.inter_subset_left hn
    exact hne (hx.2 i hi)

theorem minimal_obstruction_iff {I : Issue X} {A : Set ι} {S : Set X} (h0 : (∅ : Set X) ∈ I) :
    Minimal (Obstruction I t A Γ) S ↔ S ⊆ Γ ∧ IsObstruction I S ∧ Inseparable t A S := by
  constructor
  · rintro ⟨⟨hS, -, hSI, hA⟩, hmin⟩
    refine ⟨hS, ⟨hSI, fun T hT => by_contra fun hTI => hT.2 (hmin ⟨hT.1.trans hS, ?_, hTI,
      fun i hi x hx y hy => hA i hi x (hT.1 hx) y (hT.1 hy)⟩ hT.1)⟩, hA⟩
    exact Set.nonempty_iff_ne_empty.2 fun e => hTI (e ▸ h0)
  · rintro ⟨hS, hob, hA⟩
    refine ⟨⟨hS, Set.nonempty_iff_ne_empty.2 fun e => hob.1 (e ▸ h0), hob.1, hA⟩, fun T hT hTS => ?_⟩
    by_contra hST
    exact hT.2.2.1 (hob.2 T (HasSubset.Subset.ssubset_of_not_subset hTS hST))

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

theorem exists_settleable_union_iff_isObstruction [DecidableEq ι] {Y : Type} [Nonempty Y] (R : X → Y → Prop)
    (A B : Finset ι) (hΓ : Γ.Finite) :
    (∃ n, Settling.Settleable R t (↑(A ∪ B) : Set ι) n Γ) ↔
      ∀ S ⊆ Γ, IsObstruction (mentionSome R) S → Inseparable t (↑A : Set ι) S → ∃ i ∈ (↑B : Set ι), Breaks t i S := by
  rw [BoundaryWitnesses.exists_settleable_iff_sufficient, Finset.coe_union,
    sufficient_union_iff_isObstruction (mentionSome_down R) (Settling.Obstructions.AccessWitness.empty_mem_mentionSome R) hΓ]

theorem cells_iff_hits_minimal_iff {O : ι → Type} [Finite X] {I : Issue X} (hI : DownClosed I)
    (o : (i : ι) → X → O i) (Γ : Set X) :
    ((∀ c, Γ ∩ (fun w i => o i w) ⁻¹' {c} ∈ I) ↔
        ∀ S ⊆ Γ, IsObstruction I S → ∃ i, ∃ x ∈ S, ∃ y ∈ S, o i x ≠ o i y) ↔
      (∅ : Set X) ∈ I ∨ Nonempty ((i : ι) → O i) := by
  by_cases h0 : (∅ : Set X) ∈ I
  · simp only [h0, true_or, iff_true]
    refine ⟨fun h S hS hob => ?_, fun h c => by_contra fun hn => ?_⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun e : S = ∅ => hob.1 (e ▸ h0)
      by_contra hc
      push Not at hc
      refine hob.1 (hI _ S ?_ (h fun i => o i x))
      exact fun y hy => ⟨hS hy, funext fun i => hc i y hy x hx⟩
    · obtain ⟨T, hT, hob⟩ := exists_obstruction_of_not_mem (Set.toFinite _) hn
      obtain ⟨i, x, hx, y, hy, hne⟩ := h T (hT.trans Set.inter_subset_left) hob
      exact hne ((congrFun (hT hx).2 i).trans (congrFun (hT hy).2 i).symm)
  · have hno : ∀ s, s ∉ I := fun s hs => h0 (hI s ∅ (Set.empty_subset s) hs)
    have hob : IsObstruction I ∅ := ⟨h0, fun T hT => absurd (Set.empty_subset T) hT.2⟩
    have hR : ¬ ∀ S ⊆ Γ, IsObstruction I S → ∃ i, ∃ x ∈ S, ∃ y ∈ S, o i x ≠ o i y := fun h => by
      obtain ⟨i, x, hx, -⟩ := h ∅ (Set.empty_subset _) hob
      exact hx
    have hL : (∀ c, Γ ∩ (fun w i => o i w) ⁻¹' {c} ∈ I) ↔ IsEmpty ((i : ι) → O i) :=
      ⟨fun h => ⟨fun c => hno _ (h c)⟩, fun h c => h.elim c⟩
    rw [hL, or_iff_right h0, ← not_isEmpty_iff]
    exact ⟨fun h hE => hR (h.1 hE), fun h => ⟨fun hE => (h hE).elim, fun hr => (hR hr).elim⟩⟩

theorem cells_iff_hits_minimal_needs_outcome :
    ¬ ((∀ c, (Set.univ : Set Empty) ∩ (fun w (i : Unit) => (fun (_ : Unit) (e : Empty) => e) i w) ⁻¹' {c} ∈
          (∅ : Issue Empty)) ↔
        ∀ S ⊆ (Set.univ : Set Empty), IsObstruction (∅ : Issue Empty) S →
          ∃ i, ∃ x ∈ S, ∃ y ∈ S, (fun (_ : Unit) (e : Empty) => e) i x ≠ (fun (_ : Unit) (e : Empty) => e) i y) := by
  rw [cells_iff_hits_minimal_iff (fun _ _ _ h => h)]
  rintro (h | h)
  exacts [h, h.elim fun c => (c ()).elim]

theorem constantExcludes_of_sufficient {Y : Type} [Nonempty Y] {R : X → Y → Prop}
    (h : Sufficient (mentionSome R) t J Γ) :
    Support.Excludes (obsBase R Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ J := by
  rw [Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem]
  rw [sufficient_iff_no_obstruction (mentionSome_down R)] at h
  rintro S ⟨⟨hS, hob⟩, hJ⟩
  refine h S ⟨hS, Set.nonempty_iff_ne_empty.2 ?_, hob.1, hJ⟩
  rintro rfl
  exact hob.1 (Settling.Obstructions.AccessWitness.empty_mem_mentionSome R)

theorem constantExcludes_iff_sufficient {Y : Type} [Nonempty Y] {R : X → Y → Prop} (hc : ObsComplete (mentionSome R) Γ) :
    Support.Excludes (obsBase R Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ J ↔
      Sufficient (mentionSome R) t J Γ := by
  refine ⟨fun h => ?_, constantExcludes_of_sufficient⟩
  rw [Support.excludes_univ_iff, Set.eq_empty_iff_forall_notMem] at h
  rw [sufficient_iff_no_obstruction (mentionSome_down R)]
  rintro S ⟨hS, -, hSI, hJ⟩
  obtain ⟨T, hT, hob⟩ := hc S hS hSI
  exact h T ⟨⟨hT.trans hS, hob⟩, fun i hi x hx y hy => hJ i hi x (hT hx) y (hT hy)⟩

theorem constantSupport_iff {Y : Type} [Nonempty Y] {R : X → Y → Prop} (hc : ObsComplete (mentionSome R) Γ)
    (C S : Set ι) :
    Support.IsSupport (obsBase R Γ) (fun i S => ∀ x ∈ S, ∀ y ∈ S, t i x = t i y) (fun _ => ()) Set.univ C S ↔
      S ⊆ C ∧ Sufficient (mentionSome R) t S Γ ∧ ∀ T, T ⊂ S → ¬ Sufficient (mentionSome R) t T Γ := by
  unfold Support.IsSupport
  simp only [constantExcludes_iff_sufficient hc]

end Cascade.Choice.Transversal
