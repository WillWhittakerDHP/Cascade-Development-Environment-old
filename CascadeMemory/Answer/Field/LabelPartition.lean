import Mathlib.Order.Setoid.Partition

/-!
# When report labels partition the cases

`K r x` says that the label `r` is compatible with the case `x`.  The realized labels, those compatible with some
case, partition the cases exactly when each case has one compatible label.  The labels index the parts: two labels with
the same cases do not partition them, though they give a single part.  That one label excludes another needs only
that their sets of cases are disjoint (`Set.disjoint_left`), whether or not every case has a label.

Neither condition is automatic. Labels with the cases `{1, 2}` and `{2, 3}` do not exclude each other; labels with
`{1}` and `{2}` do, and leave a case `3` with no label. When only the sets of cases matter, take the distinct sets as
the labels: the injectivity condition then holds by itself.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.LabelSelection

theorem existsUnique_label_iff {X R : Type*} (K : R → X → Prop) :
    (∀ x, ∃! r, K r x) ↔
      Setoid.IsPartition ((fun r => {x | K r x}) '' {r | ∃ x, K r x}) ∧
        Set.InjOn (fun r => {x | K r x}) {r | ∃ x, K r x} := by
  constructor
  · refine fun h => ⟨⟨?_, fun x => ?_⟩, ?_⟩
    · rintro ⟨r, ⟨x, hx⟩, e⟩
      exact Set.eq_empty_iff_forall_notMem.1 e x hx
    · obtain ⟨r, hr, hu⟩ := h x
      refine ⟨_, ⟨⟨r, ⟨x, hr⟩, rfl⟩, hr⟩, ?_⟩
      rintro _ ⟨⟨s, -, rfl⟩, hs⟩
      rw [hu s hs]
    · rintro r ⟨x, hx⟩ s - e
      exact (h x).unique hx (e.subset hx)
  · rintro ⟨⟨-, h⟩, hinj⟩ x
    obtain ⟨_, ⟨⟨r, hr, rfl⟩, hx⟩, hu⟩ := h x
    exact ⟨r, hx, fun s hs => hinj ⟨x, hs⟩ hr (hu _ ⟨⟨s, ⟨x, hs⟩, rfl⟩, hs⟩)⟩

end Cascade.Answer.Field.LabelSelection
