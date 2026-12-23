import CascadeMemory.Inquiry.Revision.Justification

/-!
# What derivation from supplied justifications does not give

A node is in when the supplied justifications derive it from the entries asserted.  That is neither sound nor complete
for the contents (`derivation_unsound_incomplete`): a justification may add a constraint that its antecedents do not
imply, and a content may hold in every case left while no justification derives its node.  So a label of environments,
as in de Kleer's assumption-based truth maintenance, is complete only relative to the justifications supplied, whereas
`Cascade.Support.Excludes` speaks of every case of the base.  Derivation is sound exactly when each rule is
sound on the base (`Cascade.Histories.Records.Consequences.derivation_preserves_families_iff`).

A justification may have infinitely many antecedents, and a node infinitely many justifications.  Then a node that can
be derived need not have a least environment, nor any minimal or finite one (`no_minimal_environment`).  This is
about the entries that derive a node; the minimal supports of an exclusion are another matter, and on a finite
catalogue they exist (`Cascade.Support.recorded_iff_support`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

/-- Node `1` says `true` and is justified by node `0`, which says nothing.  Node `2` says what node `1` says and has no
justification.  First, `{0}` asserted and its family with and without derivation; then, `{1}` is a support of the
exclusion of `false`, the content of `2` holds in every case it leaves, and `2` is not in. -/
theorem derivation_unsound_incomplete :
    let J : JInquiry Bool (Fin 3) := ⟨.univ, fun t m => t ≠ 0 → m = true, fun t => {A | t = 1 ∧ A = {0}}⟩
    (fam J {0} = {true} ∧ Support.fam J.base J.content {0} = .univ) ∧
      Support.IsSupport J.base J.content id {false} .univ {1} ∧ (∀ m ∈ fam J {1}, J.content 2 m) ∧ ¬ In J {1} 2 := by
  intro J
  have h1 : In J {0} 1 := .derived (A := {0}) ⟨rfl, rfl⟩ fun s hs => .asserted hs
  refine ⟨⟨?_, ?_⟩, ⟨Set.subset_univ _, ?_, fun T hT h => ?_⟩, fun m hm _ => hm.2 1 (.asserted rfl) (by decide), ?_⟩
  · ext m
    exact ⟨fun h => h.2 1 h1 (by decide), fun h => ⟨trivial, fun _ _ _ => h⟩⟩
  · ext m
    simp [Support.fam, J]
  · intro m hm
    simpa using hm.2 1 rfl (by decide)
  · obtain rfl := Set.ssubset_singleton_iff.1 hT
    exact h false ⟨trivial, by simp⟩ rfl
  · rintro (h | ⟨⟨h, -⟩, -⟩) <;> simp at h

/-- The numbers have no justification, and `none` has each tail of the numbers as one. -/
def tails {M : Type} (base : Set M) (content : Option ℕ → M → Prop) : JInquiry M (Option ℕ) :=
  ⟨base, content, fun t => {A | t = none ∧ ∃ n, A = some '' Set.Ici n}⟩

variable {M : Type} (base : Set M) (content : Option ℕ → M → Prop)

theorem in_tails_iff {F : Set (Option ℕ)} (hF : none ∉ F) :
    In (tails base content) F none ↔ ∃ n, some '' Set.Ici n ⊆ F := by
  constructor
  · rintro (h | ⟨⟨-, n, rfl⟩, h⟩)
    · exact absurd h hF
    · refine ⟨n, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      rcases h _ ⟨k, hk, rfl⟩ with h | ⟨⟨h, -⟩, -⟩
      exacts [h, nomatch h]
  · rintro ⟨n, h⟩
    exact .derived ⟨rfl, n, rfl⟩ fun s hs => .asserted (h hs)

theorem no_minimal_environment :
    In (tails base content) (Set.range some) none ∧ ∀ F ⊆ Set.range some, In (tails base content) F none →
      F.Infinite ∧ ∃ F' ⊂ F, In (tails base content) F' none := by
  refine ⟨(in_tails_iff _ _ (by simp)).2 ⟨0, Set.image_subset_range _ _⟩, fun F hF h => ?_⟩
  have h0 : none ∉ F := fun h => by simpa using hF h
  obtain ⟨n, hn⟩ := (in_tails_iff _ _ h0).1 h
  refine ⟨((Set.Ici_infinite n).image (Option.some_injective ℕ).injOn).mono hn, some '' Set.Ici (n + 1), ?_,
    (in_tails_iff _ _ (by simp)).2 ⟨n + 1, le_rfl⟩⟩
  refine ((Set.image_mono (Set.Ici_subset_Ici.2 n.le_succ)).trans hn).ssubset_of_mem_notMem
    (hn ⟨n, Set.self_mem_Ici, rfl⟩) (by simp)

end Cascade.Inquiry.Revision.Justification
