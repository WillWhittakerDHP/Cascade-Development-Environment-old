import CascadeMemory.Organization.CellScope.ClassesRead
import CascadeMemory.Organization.CellScope.Completion

/-!
# Stability under listing more bearers and filling entries together

On the class-blob fragment a verdict survives every completion of a classification exactly when it survives finitely many:
those that change undecided entries of listed candidates at the classes read, and give the unlisted candidates an assignment
over these classes (`completion_stable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- `D` says which entries are decided.  When it decides the entries at bearers that some class of the entry's perspective
holds, the changes are the fillings of the gaps `unclassifiedAlong` reports. -/
theorem completion_stable_iff (D : ℕ → ℕ → Prop) (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    (∀ S', Completion D S S' →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ↔
    ∀ T ⊆ readClasses S I q ×ˢ I.toA.candBearers.toFinset, (∀ e ∈ T, ¬ D e.1 e.2) →
      ∀ α : (unlistedCands S I).toFinset → Option (readClasses S I q → Bool),
        semanticAnswer { I with org := (extend (changeEntries S T) (unlistedCands S I) (assignOn α)).org } q =
          semanticAnswer { I with org := S.org } q := by
  classical
  refine ⟨fun h T _ hT α => h _ ⟨rfl, rfl, fun b hb => List.mem_append_left _ hb, fun k b hb hD => ?_⟩,
    fun h S' hS' => ?_⟩
  · have : (k, b) ∉ T := fun hm => hT _ hm hD
    simp [extend, changeEntries, hb, this]
  · rw [← h ((readClasses S I q ×ˢ I.toA.candBearers.toFinset).filter
      fun e => e.2 ∈ S.bs ∧ S'.cls e.1 e.2 ≠ S.cls e.1 e.2) (Finset.filter_subset _ _)
      (fun e he hD => (Finset.mem_filter.1 he).2.2 (hS'.cls_eq _ _ (Finset.mem_filter.1 he).2.1 hD))
      fun b => if (b : ℕ) ∈ S'.bs then some fun j => S'.cls j b else none]
    refine semanticAnswer_congr_read hS'.np_eq hS'.ks_eq hk (fun b hb => ?_) fun b hb hbE j hj => ?_
    · by_cases hbS : b ∈ S.bs
      · simp [extend, changeEntries, hbS, hS'.listed b hbS]
      · by_cases hb' : b ∈ S'.bs <;> simp [extend, changeEntries, hbS, assignOn, mem_unlistedCands, hb, hb']
    · have hj' : j ∈ readClasses S I q := hj
      by_cases hbS : b ∈ S.bs
      · cases h : S'.cls j b <;> cases h' : S.cls j b <;> simp [extend, changeEntries, hbS, hj', hb, h, h']
      · by_cases hb' : b ∈ S'.bs <;> simp_all [extend, changeEntries, assignOn, mem_unlistedCands]

end Cascade.Organization.CellScope.Listing
