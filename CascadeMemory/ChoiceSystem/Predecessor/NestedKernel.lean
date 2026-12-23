import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# The kernel of recurrent progress

`recur M G` is the nested fixed point `νX. μY. (G ∩ P X) ∪ P Y`, which asks the chooser to keep
returning to `G`, where the kernel `V` asks only to stay admitted.  Finite response sets make each
inner fixed point the union of its finite stages.  If moreover the finite-witness condition
holds at every admitted state, the outer one is the intersection of its finite iterates exactly when
each state of that intersection has one bound on the inner stage that serves for every iterate.

As for `V`, an enabled choice with an empty response set counts as success.  When every enabled choice has a
response, each state of `recur M G` can reach a state of `G` with an enabled choice whose responses all lie in
`recur M G` again (`recur_subset_reaches`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

variable {S C : Type} (M : ChoiceSys S C) (G : Set S)

/-- One step of the inner recursion: progress into `X` now, or a step into `Y`. -/
def progress (X : Set S) : Set S →o Set S where
  toFun Y := G ∩ P M X ∪ P M Y
  monotone' _ _ h := Set.union_subset_union_right _ ((P M).mono h)

/-- The inner fixed point `μY. (G ∩ P X) ∪ P Y`: a visit to `G` followed by a step into `X`. -/
def visit : Set S →o Set S where
  toFun X := OrderHom.lfp (progress M G X)
  monotone' _ _ h := OrderHom.lfp.mono fun _ =>
    Set.union_subset_union_left _ (Set.inter_subset_inter_right _ ((P M).mono h))

/-- The kernel of recurrent progress, `νX. μY. (G ∩ P X) ∪ P Y`. -/
def recur : Set S := OrderHom.gfp (visit M G)

/-- The `n`-th inner stage: the visit to `G` comes within `n` states. -/
def visitStage (X : Set S) (n : ℕ) : Set S := (progress M G X)^[n] ∅

/-- The `n`-th outer iterate. -/
def recurIter (n : ℕ) : Set S := (visit M G)^[n] Set.univ

theorem visitStage_succ (X : Set S) (n : ℕ) :
    visitStage M G X (n + 1) = G ∩ P M X ∪ P M (visitStage M G X n) :=
  Function.iterate_succ_apply' _ _ _

theorem visitStage_mono (n : ℕ) : Monotone fun X => visitStage M G X n := by
  intro X Y h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [visitStage_succ]
    exact Set.union_subset_union (Set.inter_subset_inter_right _ ((P M).mono h)) ((P M).mono ih)

theorem visitStage_sub (X : Set S) (n : ℕ) : visitStage M G X n ⊆ visit M G X := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [visitStage_succ]
    exact ((progress M G X).mono ih).trans (progress M G X).map_lfp.le

theorem visit_eq_iUnion (hfin : ∀ s c, M.en s c → (M.resp s c).Finite) (X : Set S) :
    visit M G X = ⋃ n, visitStage M G X n := by
  have hm : Monotone (visitStage M G X) :=
    (progress M G X).monotone.monotone_iterate_of_le_map (Set.empty_subset _)
  refine (OrderHom.lfp_le _ ?_).antisymm (Set.iUnion_subset (visitStage_sub M G X))
  rintro s (hs | ⟨ha, c, hc, h⟩)
  · exact Set.mem_iUnion.2 ⟨1, visitStage_succ M G X 0 ▸ .inl hs⟩
  · obtain ⟨n, hn⟩ := (hm.directed_le.exists_mem_subset_of_finset_subset_biUnion
      (s := (hfin s c hc).toFinset) (by simpa using h))
    exact Set.mem_iUnion.2 ⟨n + 1, visitStage_succ M G X n ▸ .inr ⟨ha, c, hc, by simpa using hn⟩⟩

theorem recur_subset_reaches (hne : ∀ s c, M.en s c → (M.resp s c).Nonempty) :
    recur M G ⊆ {s | ∃ t ∈ G ∩ P M (recur M G),
      Relation.ReflTransGen (fun a b => ∃ c, M.en a c ∧ b ∈ M.resp a c) s t} := by
  have h : visit M G (recur M G) = recur M G := (visit M G).map_gfp
  refine h.ge.trans (OrderHom.lfp_le _ ?_)
  rintro s (hs | ⟨-, c, hc, hr⟩)
  · exact ⟨s, hs, .refl⟩
  · obtain ⟨b, hb⟩ := hne s c hc
    obtain ⟨t, ht, hbt⟩ := hr hb
    exact ⟨t, ht, .head ⟨c, hc, hb⟩ hbt⟩

theorem recur_eq_iInter_iff (hfw : ∀ s ∈ M.adm, FW M s)
    (hfin : ∀ s c, M.en s c → (M.resp s c).Finite) :
    recur M G = ⋂ n, recurIter M G n ↔
      ∀ s ∈ ⋂ n, recurIter M G n, ∃ N, ∀ n, s ∈ visitStage M G (recurIter M G n) N := by
  have hanti : Antitone (recurIter M G) :=
    (visit M G).monotone.antitone_iterate_of_map_le (Set.subset_univ _)
  constructor
  · intro h s hs
    rw [← h, recur, ← OrderHom.map_gfp, visit_eq_iUnion M G hfin] at hs
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hs
    exact ⟨N, fun n => visitStage_mono M G N (h.le.trans (Set.iInter_subset _ n)) hN⟩
  · intro h
    have co : ∀ N s, (∀ n, s ∈ visitStage M G (recurIter M G n) N) →
        s ∈ visitStage M G (⋂ n, recurIter M G n) N := by
      intro N
      induction N with
      | zero => exact fun s hs => hs 0
      | succ N ih =>
        intro s hs
        simp only [visitStage_succ] at hs ⊢
        have hD : Antitone fun n => visitStage M G (recurIter M G n) N :=
          (visitStage_mono M G N).comp_antitone hanti
        by_cases h1 : ∀ n, s ∈ G ∩ P M (recurIter M G n)
        · exact .inl ⟨(h1 0).1, mem_P_iInter_of_fw M (hfw s (h1 0).2.1) _ hanti fun n => (h1 n).2⟩
        · obtain ⟨k, hk⟩ := not_forall.1 h1
          have h2 : ∀ n, s ∈ P M (visitStage M G (recurIter M G n) N) := fun n =>
            (P M).mono (hD (le_max_left n k)) <| (hs (max n k)).resolve_left fun hx =>
              hk ⟨hx.1, (P M).mono (hanti (le_max_right n k)) hx.2⟩
          exact .inr ((P M).mono (fun t ht => ih t (Set.mem_iInter.1 ht))
            (mem_P_iInter_of_fw M (hfw s (h2 0).1) _ hD h2))
    refine Set.Subset.antisymm (Set.subset_iInter fun n => ?_) ?_
    · induction n with
      | zero => exact Set.subset_univ _
      | succ n ih =>
        rw [recurIter, Function.iterate_succ_apply', recur, ← OrderHom.map_gfp]
        exact (visit M G).mono ih
    · refine (visit M G).le_gfp fun s hs => ?_
      obtain ⟨N, hN⟩ := h s hs
      exact visitStage_sub M G _ N (co N s hN)

end Cascade.ChoiceSystem.Predecessor
