import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# Common histories under a supplied alignment of occurrences

`hasCommonHistory_iff` compares the `n`-th occurrences of a kind in different records.  An alignment says instead,
by common names, which entries of different records are one occurrence.  Names can be read as kinds, each
occurring at most once, so `hasCommonHistory_iff` also decides whether one history respects a given alignment.
In an alignment with a common history the names on kinds that two observers both watch are the same in both
records and in the same order (`hasCommonHistory_pair_iff`): observers who miss nothing leave no other matching.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

variable {L : Type} {ι : Type*} {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {u : ι → List L}

/-- Records have a common history exactly when some alignment of their entries has one: names `a i` for the entries
of each record, a name carrying its kind and used once in a record, and a history of names from which every
observer would have made `a i`.  If only some alignments are admissible, `a` ranges over those, and the clause on
the right decides each. -/
theorem hasCommonHistory_iff_exists_alignment [DecidableEq L] : HasCommonHistory A u Set.univ ↔
    ∃ a : ι → List (L × ℕ), (∀ i, (a i).Nodup ∧ (a i).map Prod.fst = u i) ∧
      RecordsWithin (fun i e => A i e.1) a ∧ {e | ∃ i, e ∈ a i}.Finite ∧
      (∀ i j e, A i e.1 → A j e.1 → (e ∈ a i ↔ e ∈ a j)) ∧ ∀ p, ¬ Relation.TransGen (Precedes a) p p := by
  have hmap : ∀ i (b : List (L × ℕ)), (proj (fun e => A i e.1) b).map Prod.fst = proj (A i) (b.map Prod.fst) :=
    fun i b => by simp [proj, List.filter_map, Function.comp_def]
  have count : ∀ {b c : List (L × ℕ)}, b.Nodup → c.Nodup → ∀ e, (b.count e = c.count e ↔ (e ∈ b ↔ e ∈ c)) :=
    fun hb hc e => by
      rw [hb.count, hc.count]; split_ifs <;> simp_all
  constructor
  · rintro ⟨w, hw⟩
    have hb : w.zipIdx.Nodup := .of_map _ (List.nodup_zipIdx_map_snd w)
    let a : ι → List (L × ℕ) := fun i => proj (fun e => A i e.1) w.zipIdx
    have ha : ∀ i, (a i).Nodup := fun i => hb.filter _
    obtain ⟨h1, h2, h3, h4⟩ := hasCommonHistory_iff.1 (⟨w.zipIdx, fun _ _ => rfl⟩ :
      HasCommonHistory (fun i (e : L × ℕ) => A i e.1) a Set.univ)
    refine ⟨a, fun i => ⟨ha i, ?_⟩, h1, h2, fun i j e hi hj => (count (ha i) (ha j) e).1 (h3 i j e hi hj), h4⟩
    rw [hmap, List.zipIdx_map_fst, hw i trivial]
  · rintro ⟨a, ha, h1, h2, h3, h4⟩
    obtain ⟨w, hw⟩ := hasCommonHistory_iff.2 ⟨h1, h2, fun i j e hi hj =>
      (count (ha i).1 (ha j).1 e).2 (h3 i j e hi hj), h4⟩
    exact ⟨w.map Prod.fst, fun i _ => by rw [← hmap, hw i trivial, (ha i).2]⟩

end Cascade.Histories.JointReturns.CommonHistory
