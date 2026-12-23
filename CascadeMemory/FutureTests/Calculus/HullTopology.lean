import CascadeMemory.Agreement.ProfileTests.ClosedFamilies
import CascadeMemory.FutureTests.Calculus.AdmissionTests
import CascadeMemory.FutureTests.Calculus.HullClosureGap

/-!
# When the greatest reconstruction is the topological closure

For any tests `S`, closure in the topology they generate is the hull over their finite intersections, which are the
tests on which nonemptiness after admissions of members of `S` depends (`closure_eq_hull_admit`,
`mem_tests_admit_iff`).  The hull over `S` itself is the closure, for every family, exactly when each finite
intersection of tests, the whole set included, is a union of tests (`hull_eq_closure_iff`).  Closure of `S` under
intersection, with the whole set in `S`, suffices for this (`hull_eq_closure`) and is not necessary: the finite-window
cells reconstruct the closure in the product of discrete topologies (`hull_windows_eq_closure`), although two of them
may be disjoint and the empty set is not one of them.  So from the sequences of finite support finite windows
reconstruct every sequence (`hull_windows_finite_support`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

open TopologicalSpace (generateFrom)

variable {X : Type*}

theorem closure_eq_hull_admit (S : Set (Set X)) (D : Set X) :
    @closure X (generateFrom S) D = hull (Tests Admit {Set.univ} {w | ∀ A ∈ w, A ∈ S}) D := by
  let _ := generateFrom S
  ext x
  rw [(TopologicalSpace.isTopologicalBasis_of_subbasis rfl).mem_closure_iff]
  constructor
  · intro h T hT hx
    obtain ⟨_, rfl, F, hF, rfl⟩ := (mem_tests_admit_iff _ _ _).1 hT
    obtain ⟨y, hy, hD⟩ := h _ ⟨F, ⟨F.finite_toSet, hF⟩, rfl⟩ hx.2
    exact ⟨y, hD, trivial, hy⟩
  · rintro h _ ⟨F, ⟨hf, hF⟩, rfl⟩ hx
    obtain ⟨y, hD, -, hy⟩ := h _ ((mem_tests_admit_iff _ _ _).2 ⟨_, rfl, hf.toFinset, by simpa, rfl⟩)
      ⟨trivial, by simpa using hx⟩
    exact ⟨y, by simpa using hy, hD⟩

theorem hull_eq_closure_iff (S : Set (Set X)) :
    (∀ D, hull S D = @closure X (generateFrom S) D) ↔ ∀ F ⊆ S, F.Finite → Covered S (⋂₀ F) := by
  let _ := generateFrom S
  constructor
  · intro h F hF hf x hx
    by_contra hn
    have hc : x ∈ closure (⋂₀ F)ᶜ := h _ ▸ fun T hT hxT => by
      obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 fun hs => hn ⟨T, hT, hxT, hs⟩
      exact ⟨y, hy', hy⟩
    have ho : IsOpen (⋂₀ F) := hf.isOpen_sInter fun T hT => .basic T (hF hT)
    exact (ho.isClosed_compl.closure_eq ▸ hc) hx
  · refine fun h D => Set.Subset.antisymm (fun x hx => ?_) (HullClosureGap.closure_subset_hull S D)
    rw [(TopologicalSpace.isTopologicalBasis_of_subbasis rfl).mem_closure_iff]
    rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩ hxF
    obtain ⟨T, hT, hxT, hs⟩ := h F hF hf x hxF
    obtain ⟨y, hy, hyT⟩ := hx T hT hxT
    exact ⟨y, hs hyT, hy⟩

theorem hull_windows_eq_closure {I : Type} {A : I → Type} [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    (D : Set (∀ i, A i)) :
    hull {T | ∃ (s : Finset I) (x : ∀ i, A i), T = {y | ∀ i ∈ s, x i = y i}} D = closure D := by
  rw [← Agreement.ProfileTests.hull_finite_eq_closure]
  ext x
  constructor
  · exact fun h s => h _ ⟨s, x, rfl⟩ fun _ _ => rfl
  · rintro h _ ⟨s, z, rfl⟩ hx
    obtain ⟨y, hy, e⟩ := h s
    exact ⟨y, hy, fun i hi => (hx i hi).trans (e i hi)⟩

theorem hull_windows_finite_support :
    hull {T | ∃ (s : Finset ℕ) (x : ℕ → Bool), T = {y | ∀ i ∈ s, x i = y i}} {y : ℕ → Bool | {i | y i = true}.Finite} =
      Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rintro _ ⟨s, z, rfl⟩ -
  exact ⟨fun i => decide (i ∈ s) && z i, s.finite_toSet.subset fun i hi => by simp_all, fun i hi => by simp [hi]⟩

end Cascade.FutureTests.Calculus
