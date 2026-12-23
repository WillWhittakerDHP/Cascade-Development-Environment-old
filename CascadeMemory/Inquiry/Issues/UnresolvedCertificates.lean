import CascadeMemory.Inquiry.Issues.AvoidedResponses

/-!
# Witness size as certificate complexity

A set `C` of situations certifies that `Γ` does not resolve when every state agreeing with `Γ` on `C` fails to resolve.
For a downward-closed issue the witness size is the worst-case size of the least such certificate: the 1-certificate
complexity of the indicator of not resolving.  For a graph, write a state by the vertices outside it: an independent set
`X` is then a false point of the disjunction over the edges `jk` of `x_j ∧ x_k`, and over finitely many vertices the
0-certificate complexity of this formula is the largest size of a minimal vertex cover.  Deciding whether that is at
least `k` is known to be NP-complete.  A true point has a 1-certificate of two vertices, the ends of an edge, so for `k`
at least 3 the same holds for the larger of the 0- and 1-certificate complexities.  Neither hardness is proved here.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.UnresolvedCertificates

open _root_.Inquiry.Resolution ObstructionBreaking

theorem certifies_iff {W : Type} {I : Issue W} (hI : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (Γ C : Set W) :
    (∀ Δ, Δ ∩ C = Γ ∩ C → Δ ∉ I) ↔ Γ ∩ C ∉ I :=
  ⟨fun h => h _ (by rw [Set.inter_assoc, Set.inter_self]),
    fun h _ e hΔ => h (e ▸ hI _ _ Set.inter_subset_left hΔ)⟩

theorem kWitnessed_iff_certificates {W : Type} {I : Issue W} (hI : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (k : ℕ) :
    KWitnessed k I ↔ ∀ Γ ∉ I, ∃ C : Set W, C.encard ≤ k ∧ ∀ Δ, Δ ∩ C = Γ ∩ C → Δ ∉ I := by
  simp only [certifies_iff hI]
  refine ⟨fun h Γ hΓ => ?_, fun h Γ hT => ?_⟩
  · by_contra! hc
    exact hΓ (h Γ fun T hT hk => Set.inter_eq_right.2 hT ▸ hc T hk)
  · by_contra hΓ
    obtain ⟨C, hC, hn⟩ := h Γ hΓ
    exact hn (hT _ Set.inter_subset_left ((Set.encard_le_encard Set.inter_subset_right).trans hC))

variable {V : Type} (G : SimpleGraph V)

theorem certifies_isIndepSet_iff (X C : Set V) :
    (∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔ G.IsVertexCover (C \ X) := by
  simp only [← SimpleGraph.isVertexCover_compl]
  refine ⟨fun h => ?_, fun h Y e => h.subset fun v (hv : v ∈ C \ X) hY => hv.2 (e ▸ ⟨hY, hv.1⟩ : v ∈ X ∩ C).1⟩
  convert h (X ∪ Cᶜ) (by ext; simp; tauto) using 1
  ext; simp; tauto

theorem certifies_maximal_isIndepSet_iff {X : Set V} (hX : Maximal G.IsIndepSet X) (C : Set V) :
    (∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔ Xᶜ ⊆ C := by
  have hm := (AvoidedResponses.minimal_isVertexCover_iff G Xᶜ).2 (by rwa [compl_compl])
  rw [certifies_isIndepSet_iff]
  exact ⟨fun h => (hm.2 h fun _ hv => hv.2).trans Set.sdiff_subset, fun h => hm.1.subset fun _ hv => ⟨h hv, hv⟩⟩

theorem certificates_isIndepSet_iff [Finite V] (k : ℕ) :
    (∀ X, G.IsIndepSet X → ∃ C : Set V, C.encard ≤ k ∧ ∀ Y, Y ∩ C = X ∩ C → G.IsIndepSet Y) ↔
      ∀ S, Minimal G.IsVertexCover S → S.encard ≤ k := by
  refine ⟨fun h S hS => ?_, fun h X hX => ?_⟩
  · have hm := (AvoidedResponses.minimal_isVertexCover_iff G S).1 hS
    obtain ⟨C, hC, hc⟩ := h _ hm.1
    exact (Set.encard_le_encard (by simpa using (certifies_maximal_isIndepSet_iff G hm C).1 hc)).trans hC
  · obtain ⟨S, hSX, hS⟩ := exists_minimal_le_of_wellFoundedLT G.IsVertexCover Xᶜ (SimpleGraph.isVertexCover_compl.2 hX)
    refine ⟨S, h S hS, (certifies_isIndepSet_iff G X S).2 (hS.1.subset fun v hv => ⟨hv, hSX hv⟩)⟩

end Cascade.Inquiry.Issues.UnresolvedCertificates
