import CascadeMemory.Organization.Incidence.ExistentialSignatures

/-!
# The fewest kinds realizing a signature

To realize a nonempty signature is to cover the positive tests by kinds that pass no negative test, with at least one
kind even if no test is positive.  So the fewest kinds that do it solve a minimum set cover problem, after
every kind that passes a negative test is removed; if all tests are positive no kind is removed, and every set cover
problem on a nonempty finite set arises.  The covering kinds have still to be found in a list `K` of any length.  If no
possible kind passes two positive tests, at least one kind is needed for each, and the bound of
`Examples.SmallTestList.small_realizes` is attained.  So a graph with fewer places for
portions than positive tests then realizes no such signature.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.ExistentialSignatures

variable {ι κ : Type} {ev : ι → κ → Bool} {F : List ι} {K T : List κ} {b : ι → Bool}

/-- `T` enters only through its members, so repeating a kind changes nothing. -/
theorem realizes_true_iff_cover :
    Realizes ev F K true b T ↔
      T ≠ [] ∧ (∀ t ∈ T, t ∈ compatSet ev F K b) ∧ ∀ i ∈ F, b i = true → ∃ t ∈ T, ev i t = true := by
  constructor
  · exact fun h => ⟨h.2.1.2 rfl, realizes_sub_compatSet ev F h, fun i hi => (h.2.2 i hi).1⟩
  · rintro ⟨h0, hT, hc⟩
    refine ⟨fun t ht => (List.mem_filter.1 (hT t ht)).1, by simpa, fun i hi => ⟨hc i hi, fun ⟨t, ht, he⟩ => ?_⟩⟩
    exact (compatB_iff ev F).1 (List.mem_filter.1 (hT t ht)).2 i hi he

theorem length_ge_of_exclusive (hF : F.Nodup)
    (hx : ∀ t ∈ K, ∀ i ∈ F, ∀ j ∈ F, b i = true → b j = true → ev i t = true → ev j t = true → i = j)
    (h : Realizes ev F K true b T) : (F.filter b).length ≤ T.length := by
  have : Nonempty κ := ⟨(List.exists_mem_of_ne_nil T (h.2.1.2 rfl)).choose⟩
  have hw : ∀ i ∈ F.filter b, ∃ t ∈ T, ev i t = true := fun i hi =>
    (h.2.2 i (List.mem_filter.1 hi).1).1 (List.mem_filter.1 hi).2
  choose! w hw hev using hw
  have hnd : ((F.filter b).map w).Nodup := (hF.filter _).map_on fun i hi j hj e => by
    have hi' := List.mem_filter.1 hi
    have hj' := List.mem_filter.1 hj
    exact hx (w i) (h.1 _ (hw i hi)) i hi'.1 j hj'.1 hi'.2 hj'.2 (hev i hi) (e ▸ hev j hj)
  simpa using (hnd.subperm (List.forall_mem_map.2 hw)).length_le

end Cascade.Organization.Incidence.ExistentialSignatures
