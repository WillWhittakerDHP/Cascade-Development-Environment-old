import CascadeMemory.Inspection.Reach.Basic

/-!
# What silence says about uncovered positions, by how the admitted patterns tie them to the covered ones

One examined set `Cov`, exact detection, any admitted family `Γ`; silence leaves `clearCompat {Cov} Γ`, which is `Γ` cut
down to `Histories.Edits.Examples.MissingA2.silentExact Cov`.  Silence settles "nothing in `S`" exactly when no
uncovered position of `S` can be affected without a covered one.  So, with `S` everything and the exceptions to a law as
patterns, a law can be established by examining less than everything when `Γ` is restricted.  Silence leaves
every region outside `Cov` as if untested exactly when `Γ` is closed under deleting the covered part of a pattern, and a single region `S` as if untested exactly
when no admitted pattern has a covered position in `S` and the traces of `Γ` on `S ∪ Cov` are closed under that deletion.
Every product of a family on `Cov` that admits `∅` with a family off `Cov` is closed under it.
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

variable {α : Type*} {Cov : Set α} {Γ : Set (Set α)}

theorem silence_settles_iff_dependent (S : Set α) :
    Excluded {Cov} Γ (fun P => (P ∩ S).Nonempty) ↔
      ∀ x ∈ S \ Cov, ∀ P ∈ Γ, x ∈ P → (P ∩ Cov).Nonempty := by
  rw [excluded_iff_hits]
  constructor
  · exact fun h x hx P hP hxP => h Cov rfl P hP ⟨x, hxP, hx.1⟩
  · rintro h C hC P hP ⟨x, hxP, hxS⟩
    rw [Set.mem_singleton_iff.1 hC]
    by_cases hx : x ∈ Cov
    · exact ⟨x, hxP, hx⟩
    · exact h x ⟨hxS, hx⟩ P hP hxP

/-- Under closure, silence settles an uncovered part of `S` only if no admitted pattern met it to begin with. -/
theorem silence_settles_iff_of_sdiff_mem (hΓ : ∀ P ∈ Γ, P \ Cov ∈ Γ) (S : Set α) :
    Excluded {Cov} Γ (fun P => (P ∩ S).Nonempty) ↔ ∀ P ∈ Γ, Disjoint P (S \ Cov) := by
  rw [silence_settles_iff_dependent]
  constructor
  · refine fun h P hP => Set.disjoint_left.2 fun x hxP hx => ?_
    obtain ⟨y, hy, hyC⟩ := h x hx _ (hΓ P hP) ⟨hxP, hx.2⟩
    exact hy.2 hyC
  · exact fun h x hx P hP hxP => absurd hx (Set.disjoint_left.1 (h P hP) hxP)

/-- The patterns left by silence have the same parts in `S` as those admitted before it. -/
theorem silence_untested_on_iff (S : Set α) :
    (· ∩ S) '' clearCompat {Cov} Γ = (· ∩ S) '' Γ ↔
      ∀ P ∈ Γ, Disjoint (P ∩ S) Cov ∧ P ∩ S ∈ (· ∩ (S ∪ Cov)) '' Γ := by
  constructor
  · intro h P hP
    obtain ⟨R, ⟨hR, _, rfl, hd⟩, hRP⟩ : P ∩ S ∈ (· ∩ S) '' clearCompat {Cov} Γ := h ▸ ⟨P, hP, rfl⟩
    dsimp only at hRP
    refine ⟨hRP ▸ hd.mono_left Set.inter_subset_left, R, hR, ?_⟩
    dsimp only
    rw [Set.inter_union_distrib_left, hRP, hd.inter_eq, Set.union_empty]
  · refine fun h => (Set.image_mono (Set.sep_subset _ _)).antisymm ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hd, R, hR, hRP⟩ := h P hP
    have hx : ∀ x, x ∈ R ∧ (x ∈ S ∨ x ∈ Cov) ↔ x ∈ P ∧ x ∈ S := fun x => Set.ext_iff.1 hRP x
    refine ⟨R, ⟨hR, Cov, rfl, Set.disjoint_left.2 fun x hxR hxC => ?_⟩, Set.ext fun x => ?_⟩
    · exact Set.disjoint_left.1 hd ((hx x).1 ⟨hxR, .inr hxC⟩) hxC
    · exact ⟨fun h => (hx x).1 ⟨h.1, .inl h.2⟩, fun h => ⟨((hx x).2 h).1, h.2⟩⟩

theorem silence_untested_off_iff :
    (∀ S, Disjoint S Cov → (· ∩ S) '' clearCompat {Cov} Γ = (· ∩ S) '' Γ) ↔ ∀ P ∈ Γ, P \ Cov ∈ Γ := by
  simp only [silence_untested_on_iff]
  constructor
  · intro h P hP
    obtain ⟨-, R, hR, hRP⟩ := h Covᶜ disjoint_compl_left P hP
    simpa [← hRP, Set.sdiff_eq] using hR
  · refine fun h S hS P hP => ⟨hS.mono_left Set.inter_subset_right, P \ Cov, h P hP, ?_⟩
    ext x
    have : x ∈ S → x ∉ Cov := fun h => Set.disjoint_left.1 hS h
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
    tauto

end Cascade.Inspection.Reach
