import CascadeMemory.Choice.Transversal.MinimalObstructions
import CascadeMemory.Choice.Transversal.SupplyEnumeration

/-!
# Maximal insufficient supplies

Beside held tests `A`, a supply from `B` is insufficient when it has no breaking test of some obstruction, so the
maximal insufficient supplies are the complements in `B` of the minimal sets of breaking tests
(`maximal_insufficient_iff`), while the minimal sufficient ones are the minimal transversals of those sets
(`setOf_sufficient_eq_blocker`).  A procedure that names the minimal sufficient supplies by asking which
supplies suffice must also ask about every maximal insufficient one (`maximal_mem_branch`).  The open statement here is
that both kinds can be listed together in quasi-polynomial time (`next_boundary_supply_quasipolynomial`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution

theorem maximal_insufficient_iff {X ι O : Type} {I : Issue X} {t : ι → X → O} {A B J : Set ι} {Γ : Set X}
    (hI : DownClosed I) :
    Maximal (fun J => J ⊆ B ∧ ¬ Sufficient I t (A ∪ J) Γ) J ↔
      ∃ β, Minimal (· ∈ (fun S => B ∩ breakers t S) '' {S | Obstruction I t A Γ S}) β ∧ J = B \ β := by
  have h (J : Set ι) : ¬ Sufficient I t (A ∪ J) Γ ↔ ∃ S, Obstruction I t A Γ S ∧ Disjoint J (breakers t S) := by
    simp [sufficient_union_iff hI, Set.disjoint_left, breakers]
  have hd {S : Set X} (hS : Obstruction I t A Γ S) : ¬ Sufficient I t (A ∪ B \ (B ∩ breakers t S)) Γ :=
    (h _).2 ⟨S, hS, Set.disjoint_left.2 fun _ hi hb => hi.2 ⟨hi.1, hb⟩⟩
  constructor
  · rintro ⟨⟨hJB, hJ⟩, hmax⟩
    obtain ⟨S, hS, hdis⟩ := (h J).1 hJ
    have key {S'} (hS' : Obstruction I t A Γ S') (hle : J ⊆ B \ (B ∩ breakers t S')) : J = B \ (B ∩ breakers t S') :=
      hle.antisymm (hmax ⟨Set.sdiff_subset, hd hS'⟩ hle)
    have e := key hS fun i hi => ⟨hJB hi, fun hb => Set.disjoint_left.1 hdis hi hb.2⟩
    refine ⟨_, ⟨⟨S, hS, rfl⟩, ?_⟩, e⟩
    rintro _ ⟨S', hS', rfl⟩ hle i hi
    have e' := key hS' (e ▸ Set.sdiff_subset_sdiff_right hle)
    by_contra hn
    exact (e.subset (e'.superset ⟨hi.1, hn⟩)).2 hi
  · rintro ⟨_, ⟨⟨S, hS, rfl⟩, hmin⟩, rfl⟩
    refine ⟨⟨Set.sdiff_subset, hd hS⟩, fun J ⟨hJB, hJ⟩ hle i hi => ⟨hJB hi, fun hb => ?_⟩⟩
    obtain ⟨S', hS', hdis⟩ := (h J).1 hJ
    exact Set.disjoint_left.1 hdis hi (hmin ⟨S', hS', rfl⟩ (fun x hx => by_contra fun hn =>
      Set.disjoint_left.1 hdis (hle ⟨hx.1, hn⟩) hx.2) hb).2

/-- From the tables and any list of sets of tests, a minimal sufficient or a maximal insufficient supply not yet
listed, or the answer that there is none, can be computed in quasi-polynomial time in the length of both.  Whether one
given supply suffices is decided in polynomial time from the tables, so this is an instance of the joint generation of
the minimal true and the maximal false points of a monotone function, for which such a bound is reported after M. L.
Fredman and L. Khachiyan, *On the complexity of dualization of monotone disjunctive normal forms*, J. Algorithms 21
(1996), 618-628; it is not proved here.  Listing the minimal supplies alone is `next_supply_quasipolynomial`. -/
def next_boundary_supply_quasipolynomial : Wanted := ⟨∃
    (f : (Σ T : Tables, List (Finset (Fin T.m))) → List Bool) (c : ℕ)
    (M : Turing.TM2ComputableInTime Tables.bits id f), (∀ k, M.time k ≤ 2 ^ (Nat.log 2 k + 1) ^ c) ∧ ∀ T L,
      (f ⟨T, L⟩ = [] ∧ ∀ B, T.MinimalSupply B ∨ Maximal (¬ T.Supplies ·) B → B ∈ L) ∨
        ∃ B ∉ L, (T.MinimalSupply B ∨ Maximal (¬ T.Supplies ·) B) ∧ f ⟨T, L⟩ = true :: word B⟩

end Cascade.Choice.Transversal
