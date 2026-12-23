import CascadeMemory.Histories.Records.Alignments
import CascadeMemory.Histories.Records.ClockDecoders
import CascadeMemory.Histories.Time.Clocks
import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Inquiry.Revision.Justification

/-!
# Overlapping names, calibrated clocks, transport along runs, and derivation

Consequences that combine the records of this folder with other parts: when two lists of clauses with overlapping names
are satisfied together, what a clock known up to a set of regradings lets one decode, when equal keys of states carry
over to the ends of runs, and which rules of derivation leave the family of cases unchanged.
-/

namespace Cascade.Histories.Records.Consequences

open Cascade.Sufficiency Time.Clocks Histories.Records Dynamics.Runs Histories.Equivalence
  Equivalence.Examples JointReturns JointReturns.Examples

/-- If `U` and `V` are disjoint the last condition is empty, and clauses about disjoint names combine by intersection.
-/
theorem sat_append_iff_agree {H N O : Type} {cs ds : List (Clause H N O)}
    {U V : Set N} (hc : ∀ c ∈ cs, ReadsOnly c U) (hd : ∀ d ∈ ds, ReadsOnly d V) (h : H) :
    Sat (cs ++ ds) h ↔ ∃ u v : N → O,
      (∀ c ∈ cs, c h u) ∧ (∀ d ∈ ds, d h v) ∧ ∀ n ∈ U, n ∈ V → u n = v n := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w, fun c c_mem => hw c (List.mem_append_left _ c_mem),
      fun d d_mem => hw d (List.mem_append_right _ d_mem), fun _ _ _ => rfl⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun n => if n ∈ U then u n else v n, fun c hmem => ?_⟩
    rcases List.mem_append.1 hmem with hm | hm
    · exact (hc c hm h _ _ fun n hn => by simp [hn]).2 (hu c hm)
    · apply (hd c hm h _ v ?_).2 (hv c hm)
      intro n hn
      by_cases hnU : n ∈ U
      · simpa [hnU] using huv n hnU hn
      · simp [hnU]

/-- `G` need not contain the identity, as `Time.Clocks.settled_iff_invariant` asks: only the regradings of `G` relative
to one another matter. -/
theorem clock_decoder_iff_relative {E T A : Type} [Nonempty A] (G : Set (T ≃ T))
    (Q : (E → T) → A) :
    (∃ d : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading d) ↔
      ∀ t : E → T, ∀ g ∈ G, ∀ k ∈ G, Q (k.symm ∘ (g ∘ t)) = Q t := by
  have := decoder_iff_relative Set.univ ((fun g : T ≃ T => sourceReading (Equiv.refl E) fun _ => g) '' G) Q
  simp only [Set.mem_univ, true_implies, Set.forall_mem_image] at this
  exact Iff.trans ⟨fun ⟨d, h⟩ => ⟨d, fun t g hg => (h (t, g) hg).symm⟩,
    fun ⟨d, h⟩ => ⟨d, fun p hp => (h p.1 hp).symm⟩⟩ this

/-- The fibre at an actual clock reading can also be restricted by an independent history law. -/
theorem local_clock_answers {E T A : Type} (G : Set (T ≃ T)) (D : Set (E → T))
    (r : E → T) (Q : (E → T) → A) (a : A) :
    (∃ t ∈ D, ∃ g ∈ G, g ∘ t = r ∧ Q t = a) ↔
      ∃ g ∈ G, g.symm ∘ r ∈ D ∧ Q (g.symm ∘ r) = a := by
  have := mem_answersAt_iff (D := D) (H := (fun g : T ≃ T => sourceReading (Equiv.refl E) fun _ => g) '' G)
    (Q := Q) (r := r) (a := a)
  simp only [answersAt, Set.mem_ofPred_eq, Set.exists_mem_image] at this
  exact this.symm

theorem scoped_transport_iff {X L K : Type} (S : LTS X L) (κ : X → K) (P : Set X)
    (hc : Closed S P) :
    (∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ (w : List L) (z : X), Run S x w z →
       ∃ z', Run S x' w z' ∧ κ z = κ z') ↔ KeySimOn S κ P := by
  constructor
  · intro h x hx x' hx' hk a y hstep
    obtain ⟨z, hr, hz⟩ := h x hx x' hx' hk [a] y (Run.single hstep)
    obtain ⟨y', hfirst, hempty⟩ := Run.cons_iff.1 hr
    obtain rfl := Run.nil_iff.1 hempty
    exact ⟨y', hfirst, hz⟩
  · intro h x hx x' hx' hk w z hr
    exact transportOn_of_keySimOn S κ hc h hx hx' hk hr

open Inquiry.Revision.Justification

/-- Derivation leaves every asserted world family unchanged exactly for rules sound on the base.  Soundness is asked of
the worlds in the supplied base only: a rule false at a world outside it passes, and whether the base rightly excludes
that world is a premise this does not test. -/
theorem derivation_preserves_families_iff {M Tok : Type} (J : JInquiry M Tok) :
    (∀ E, fam J E = Cascade.Support.fam J.base J.content E) ↔
      ∀ t A, A ∈ J.just t → ∀ m ∈ J.base, (∀ s ∈ A, J.content s m) → J.content t m := by
  constructor
  · intro h t A hA m hm hante
    have hfamily : m ∈ fam J A := (h A).symm ▸ And.intro hm hante
    exact hfamily.2 t (In.derived hA (fun _ hs => In.asserted hs))
  · intro sound E
    apply Set.Subset.antisymm
    · intro m hm
      exact ⟨hm.1, fun t ht => hm.2 t (In.asserted ht)⟩
    · intro m hm
      refine ⟨hm.1, fun t ht => ?_⟩
      induction ht with
      | asserted hmem => exact hm.2 _ hmem
      | derived hA _ ih => exact sound _ _ hA m hm.1 ih

end Cascade.Histories.Records.Consequences
