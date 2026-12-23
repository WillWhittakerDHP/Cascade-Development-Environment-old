import CascadeMemory.Choice.Transversal.Redescription

/-!
# A non-monotone joint observation that no reading order realizes

The joint observation `ExactConverses.tEx` has the cells of the order `[b, a]` (`tEx_cells_eq_ba`).  Not every
non-monotone joint observation is an ordered one:

* `jam`: two tests on `Bool`, each alone reads the state, together they report a constant.
* `jam_not_monotone`: `{a}` suffices for the identity partition, `{a, b}` does not.
* `jam_not_ordered`: no outcome type, readings `r`, effects `e` and order `ord` with
  `ord {i} = [i]` and `i ∈ ord J ↔ i ∈ J` give an ordered observation with `jam`'s cells.
-/

namespace Cascade.Choice.Transversal.Redescription

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal ExactConverses

open Classical in
/-- Each test alone reads the state; both together report a constant. -/
noncomputable def jam (J : Set Bool) (s : Bool) : Bool :=
  if true ∈ J ∧ false ∈ J then false else s

theorem jam_single (i s : Bool) : jam {i} s = s := by
  cases i <;> simp [jam]

theorem jam_both (s : Bool) : jam {false, true} s = «false» := by
  simp [jam]

theorem jam_not_monotone :
    Sufficient (partIssue (id : Bool → Bool)) jam {{false}} Set.univ ∧
    ¬ Sufficient (partIssue (id : Bool → Bool)) jam {{false, true}} Set.univ := by
  refine ⟨fun x _ => ⟨x, fun w hw => ?_⟩, fun h => ?_⟩
  · have := hw.2 _ rfl
    simp only [jam_single] at this
    exact this
  · obtain ⟨a, ha⟩ := h false trivial
    have h1 : id true = a := ha true
      ⟨trivial, fun K hK => by rw [Set.mem_singleton_iff.1 hK]; simp [jam_both]⟩
    have h2 : id false = a := ha false ⟨trivial, fun _ _ => rfl⟩
    exact absurd (h1.trans h2.symm) (by decide)

theorem jam_not_ordered :
    ¬ ∃ (O : Type) (r : Bool → Bool → O) (e : Bool → Bool → Bool) (ord : Set Bool → List Bool),
      (∀ i, ord {i} = [i]) ∧ (∀ J i, i ∈ ord J ↔ i ∈ J) ∧
      ∀ J (x y : Bool), (jam J x = jam J y ↔ ordered r e ord J x = ordered r e ord J y) := by
  rintro ⟨O, r, e, ord, hs, hord, hcells⟩
  have hmem : false ∈ ord {false, true} := (hord _ _).2 (by simp)
  cases h : ord {false, true} with
  | nil => rw [h] at hmem; simp at hmem
  | cons i rest =>
    have h1 := (hcells {false, true} false true).1 (by rw [jam_both, jam_both])
    simp only [ordered, h, readSeq_cons, List.cons.injEq] at h1
    have h2 := hcells {i} false true
    rw [jam_single, jam_single] at h2
    simp only [ordered, hs, readSeq_nil, readSeq_cons, List.cons.injEq, and_true] at h2
    exact absurd (h2.2 h1.1) (by decide)

end Cascade.Choice.Transversal.Redescription
