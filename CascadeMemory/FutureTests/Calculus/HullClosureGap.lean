import CascadeMemory.FutureTests.Calculus.Interface

/-!
# The hull over local cells is not the closure

`hull_eq_closure` needs `S` closed under binary intersection.  The cells of the Boolean square
(`squareTests`: each coordinate read by itself) are not.  The hull of the agreement family `{00, 11}`
over them contains `01`, and `01` is not in the closure of the family in the topology the cells generate, since
`{01} = {p.1 = false} ∩ {p.2 = true}` is open there.  Over any `S`, the hull contains the closure
(`closure_subset_hull`).
-/

namespace Cascade.FutureTests.Calculus.HullClosureGap

open Calculus

def agree : Set (Bool × Bool) := {(false, false), (true, true)}

theorem mem_hull_square : ((false, true) : Bool × Bool) ∈ hull squareTests agree := by
  intro T hT hx
  simp only [squareTests, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · simp at hx
  · exact ⟨(false, false), by simp [agree], rfl⟩
  · exact ⟨(true, true), by simp [agree], rfl⟩
  · simp at hx

theorem not_mem_closure_square :
    ((false, true) : Bool × Bool) ∉
      @closure (Bool × Bool) (TopologicalSpace.generateFrom squareTests) agree := by
  let _ : TopologicalSpace (Bool × Bool) := TopologicalSpace.generateFrom squareTests
  have o1 : IsOpen {p : Bool × Bool | p.1 = false} :=
    TopologicalSpace.GenerateOpen.basic _ (by simp [squareTests])
  have o2 : IsOpen {p : Bool × Bool | p.2 = true} :=
    TopologicalSpace.GenerateOpen.basic _ (by simp [squareTests])
  rw [mem_closure_iff]
  intro h
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := h _ (o1.inter o2) ⟨rfl, rfl⟩
  simp only [agree, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · simp at hy2
  · simp at hy1

theorem hull_ne_closure_square :
    hull squareTests agree ≠
      @closure (Bool × Bool) (TopologicalSpace.generateFrom squareTests) agree :=
  fun h => not_mem_closure_square (h ▸ mem_hull_square)

theorem closure_subset_hull {X : Type*} (S : Set (Set X)) (D : Set X) :
    @closure X (TopologicalSpace.generateFrom S) D ⊆ hull S D := by
  let _ : TopologicalSpace X := TopologicalSpace.generateFrom S
  intro x hx T hT hxT
  obtain ⟨y, hyT, hy⟩ :=
    (mem_closure_iff.mp hx) T (TopologicalSpace.GenerateOpen.basic _ hT) hxT
  exact ⟨y, hy, hyT⟩

end Cascade.FutureTests.Calculus.HullClosureGap
