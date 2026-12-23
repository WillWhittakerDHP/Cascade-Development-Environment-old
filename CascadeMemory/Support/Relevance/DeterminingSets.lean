import CascadeMemory.Support.Relevance.QuestionRelevance
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.TFAE

/-!
# When minimal determining sets survive a restriction, and when there is only one

A restriction `E ⊆ D` keeps the determining sets of `f` exactly when each pair of members of `D` with different answers
has below it a pair of members of `E` with different answers, agreeing wherever the first pair agrees.  Over finitely
many coordinates this is keeping the minimal determining sets.

Over finitely many coordinates every relevant coordinate is a single flip exactly when the flips determine `f`, and
exactly when there is one minimal determining set, which is then the set of flips.  Graft-closure (`graft_least`) is
sufficient for this and not necessary (`Limits.not_graftClosed`, `Limits.flip_least`): the condition concerns the family
and the question together.  It fails for the question `x a` on the family of all readings with `x a = x b`, whatever the
other coordinates (`equal_coordinates`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

variable {ι β γ : Type} {D E : Set (ι → β)} {f : (ι → β) → γ}

theorem exists_minDet_subset [Finite ι] {S : Set ι} (h : Determines D f S) : ∃ T ⊆ S, MinDet D f T := by
  obtain ⟨T, hT, hm⟩ := (Set.toFinite {T | Determines D f T}).exists_le_minimal h
  exact ⟨T, hT, hm.1, fun U hU hd => hU.2 (hm.2 hd hU.1)⟩

theorem determines_restrict_iff (hE : E ⊆ D) :
    (∀ J, Determines E f J ↔ Determines D f J) ↔
      ∀ x ∈ D, ∀ y ∈ D, f x ≠ f y → ∃ x' ∈ E, ∃ y' ∈ E, f x' ≠ f y' ∧ Agree x y ⊆ Agree x' y' := by
  constructor
  · intro h x hx y hy hne
    by_contra! hn
    exact hne ((h (Agree x y)).1 (fun x' hx' y' hy' ha => by_contra fun hne' => hn x' hx' y' hy' hne' ha)
      x hx y hy fun _ hi => hi)
  · refine fun h J => ⟨fun hJ x hx y hy ha => by_contra fun hne => ?_,
      fun hJ x hx y hy => hJ x (hE hx) y (hE hy)⟩
    obtain ⟨x', hx', y', hy', hne', hs⟩ := h x hx y hy hne
    exact hne' (hJ x' hx' y' hy' fun i hi => hs (ha i hi))

theorem minDet_iff_iff_determines_iff [Finite ι] :
    (∀ S, MinDet E f S ↔ MinDet D f S) ↔ ∀ J, Determines E f J ↔ Determines D f J := by
  refine ⟨fun h J => ⟨fun hJ => ?_, fun hJ => ?_⟩, fun h S => by simp only [MinDet, h]⟩
  · obtain ⟨T, hT, hm⟩ := exists_minDet_subset hJ
    exact ((h T).1 hm).1.mono hT
  · obtain ⟨T, hT, hm⟩ := exists_minDet_subset hJ
    exact ((h T).2 hm).1.mono hT

theorem unique_minDet_tfae [Finite ι] : List.TFAE [
    ∀ i, PRelevant D f i → Flip D f i,
    Determines D f {i | Flip D f i},
    ∃! S, MinDet D f S,
    ∀ S, MinDet D f S ↔ S = {i | Flip D f i}] := by
  classical
  have := Fintype.ofFinite ι
  tfae_have 1 → 2 := fun h => by
    obtain ⟨S, -, hS⟩ := exists_minDet_subset (D := D) (f := f) determines_univ
    exact hS.1.mono fun i hi => h i ((pRelevant_iff_minDet i).2 ⟨S, hS, hi⟩)
  tfae_have 2 → 4 := fun h S => by
    refine ⟨fun hS => by_contra fun hne => ?_, ?_⟩
    · exact hS.2 _ (Set.ssubset_iff_subset_ne.2 ⟨fun i hi => flip_mem_of_determines hS.1 hi, Ne.symm hne⟩) h
    · rintro rfl
      exact ⟨h, fun T hT hd => hT.2 fun i hi => flip_mem_of_determines hd hi⟩
  tfae_have 4 → 3 := fun h => ⟨_, (h _).2 rfl, fun S hS => (h S).1 hS⟩
  tfae_have 3 → 1 := fun ⟨S, _, hu⟩ i hi => by
    obtain ⟨T, hT, hiT⟩ := (pRelevant_iff_minDet i).1 hi
    exact (flip_iff_forall_minDet i).2 fun U hU => hu U hU ▸ hu T hT ▸ hiT
  tfae_finish

/-- With `β = Prop` and slot instances as coordinates these are the readings that give two instances one truth value. -/
theorem equal_coordinates [Nontrivial β] {a b : ι} (hab : a ≠ b) :
    (∀ i, ¬ Flip {x : ι → β | x a = x b} (fun x => x a) i) ∧
      MinDet {x : ι → β | x a = x b} (fun x => x a) {a} ∧ MinDet {x : ι → β | x a = x b} (fun x => x a) {b} ∧
      ¬ Determines {x : ι → β | x a = x b} (fun x => x a) {i | Flip {x : ι → β | x a = x b} (fun x => x a) i} := by
  have h0 : ¬ Determines {x : ι → β | x a = x b} (fun x => x a) ∅ := fun h => by
    obtain ⟨u, v, huv⟩ := exists_pair_ne β
    exact huv (h (fun _ => u) rfl (fun _ => v) rfl (by simp))
  have hn (i : ι) : ¬ Flip {x : ι → β | x a = x b} (fun x => x a) i := by
    rintro ⟨x, hx, y, hy, hag, hne⟩
    by_cases h : a = i
    · exact hne (hx.trans ((hag b (h ▸ hab.symm)).trans hy.symm))
    · exact hne (hag a h)
  have hm {i : ι} (h : Determines {x : ι → β | x a = x b} (fun x => x a) {i}) :
      MinDet {x : ι → β | x a = x b} (fun x => x a) {i} :=
    ⟨h, fun T hT => by rwa [Set.ssubset_singleton_iff.1 hT]⟩
  exact ⟨hn, hm fun x _ y _ h => h a rfl, hm fun x hx y hy h => hx.trans ((h b rfl).trans hy.symm), by simpa [hn]⟩

end Cascade.Support.Relevance
