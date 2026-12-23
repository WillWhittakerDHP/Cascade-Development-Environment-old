import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Language.Definability.FiniteTables
import CascadeMemory.Language.Preservation.OneSortedTranslation

/-!
# Homomorphism preservation

Over a countable signature, a sentence preserved by homomorphisms between interpretations on `ℕ` is equivalent, on those
interpretations, to a positive existential sentence (`exists_posEx_of_preserved`).  So in `bottoms_iff_posEx_of_upset` a
defining sentence of any form suffices.  This is the preservation theorem over all structures, relativised to partial
names and to quantifiers over domains; its version for finite tables is stated, not proved.
-/

set_option autoImplicit false

namespace Cascade.Language

open Filter Definability

variable {σ : Signature}

theorem exists_model_of_finite [Countable σ.sort] [Countable σ.rel] {κ : Type} {ψ : Formula σ} {θ : κ → Formula σ}
    (h : ∀ L : Finset κ, ∃ I : Interp σ ℕ, sat I Assign.empty ψ ∧ ∀ k ∈ L, sat I Assign.empty (θ k)) :
    ∃ J : Interp σ ℕ, sat J Assign.empty ψ ∧ ∀ k, sat J Assign.empty (θ k) := by
  obtain ⟨ι, U, I, h1, h2⟩ := exists_ultraproduct_of_finite h
  have : Infinite ((U : Filter ι).Germ ℕ) := .of_injective (fun n : ℕ => (n : (U : Filter ι).Germ ℕ)) fun _ _ => Germ.const_inj.1
  obtain ⟨J, -, hJ⟩ := exists_nat_model (Interp.reducedProduct U I) (K := ⟨fun _ => ∅, fun _ => none, fun _ _ => False⟩)
    ⟨fun n => n, fun _ _ => False.elim, nofun, fun _ _ => False.elim⟩
  exact ⟨J, (hJ _).2 h1, fun k => (hJ _).2 (h2 k)⟩

theorem exists_posEx_of_preserved [Countable σ.sort] [Countable σ.rel] {ψ : Formula σ}
    (hψ : ∀ I J : Interp σ ℕ, HomLE I J → sat I Assign.empty ψ → sat J Assign.empty ψ) :
    ∃ φ : Formula σ, φ.PosEx ∧ ∀ J : Interp σ ℕ, sat J Assign.empty ψ ↔ sat J Assign.empty φ := by
  classical
  have step (M : Interp σ ℕ) (hM : ∀ φ : Formula σ, φ.PosEx → (∀ I : Interp σ ℕ, sat I Assign.empty ψ →
      sat I Assign.empty φ) → sat M Assign.empty φ) : sat M Assign.empty ψ := by
    obtain ⟨N, hN, hNM⟩ := exists_model_of_finite (ψ := ψ)
      (θ := fun φ : {φ : Formula σ // φ.PosEx ∧ ¬ sat M Assign.empty φ} => .not φ.1) fun L => by
        by_contra! hn
        obtain ⟨φ, hφ, h⟩ := (sat_disj _).1 (hM (Formula.disj (L.toList.map Subtype.val))
          (disj_posEx _ (by simp only [List.mem_map]; rintro _ ⟨φ, -, rfl⟩; exact φ.2.1)) fun I hI => by
            obtain ⟨φ, hφ, h⟩ := hn I hI
            exact (sat_disj _).2 ⟨φ, List.mem_map.2 ⟨φ, Finset.mem_toList.2 hφ, rfl⟩, not_not.1 h⟩)
        obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hφ
        exact φ.2.2 h
    obtain ⟨ι, U, T, hT, hU⟩ := exists_finite_parts N.visiblePart N.visiblePart_visible
    obtain ⟨f⟩ := hU ℕ (fun _ => M) fun i => by
      obtain ⟨⟨S⟩, hV, ⟨g⟩⟩ := hT i
      refine (Table.sat_canon_iff S hV M).1 (by_contra fun hn => hNM ⟨_, Table.canon_posEx S, hn⟩ ?_)
      exact (N.sentence_visiblePart_iff _).1 ((Table.sat_canon_iff S hV _).2 ⟨g⟩)
    have : Infinite ((U : Filter ι).Germ ℕ) := .of_injective (fun n : ℕ => (n : (U : Filter ι).Germ ℕ)) fun _ _ => Germ.const_inj.1
    obtain ⟨J, hNJ, hJ⟩ := exists_nat_model _ f
    simpa using (sat_ultraproduct_iff ..).1 ((hJ ψ).1 (hψ _ _ hNJ ((N.sentence_visiblePart_iff ψ).2 hN)))
  by_contra! hn
  obtain ⟨M, h1, h2⟩ := exists_model_of_finite (ψ := .not ψ) (θ := fun φ : {φ : Formula σ // φ.PosEx ∧
      ∀ I : Interp σ ℕ, sat I Assign.empty ψ → sat I Assign.empty φ} => φ.1) fun L => by
    obtain ⟨J, h⟩ := hn (Formula.conj (L.toList.map Subtype.val))
      (conj_posEx _ (by simp only [List.mem_map]; rintro _ ⟨φ, -, rfl⟩; exact φ.2.1))
    simp only [sat_conj, List.mem_map, Finset.mem_toList] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (h' (by rintro _ ⟨φ, -, rfl⟩; exact φ.2.2 J h)).elim
    · exact ⟨J, h, fun φ hφ => h' _ ⟨φ, hφ, rfl⟩⟩
  exact h1 (step M fun φ hφ h => h2 ⟨φ, hφ, h⟩)

/-- **Homomorphism preservation for finite tables**: is every sentence preserved by homomorphisms between visible
supported tables equivalent, on those tables, to "one of these finitely many tables maps here"?  By `upset_defined` that
is a positive existential sentence.  Preservation is assumed between tables only, so `exists_posEx_of_preserved` does not
apply.  The classical counterpart is Rossman's theorem for finite structures (2008); it does not transfer without
argument, because the structures in which each name holds of at most one element are a proper subclass of them. -/
def finite_homomorphism_preservation : Cascade.Wanted :=
  ⟨∀ (σ : Signature) (ψ : Formula σ),
    (∀ U V : Table σ, U.Supported → U.toInterp.Visible → V.Supported → V.toInterp.Visible →
      HomLE U.toInterp V.toInterp → sat U.toInterp Assign.empty ψ → sat V.toInterp Assign.empty ψ) →
    ∃ ts : List (Table σ), (∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) ∧
      ∀ V : Table σ, V.Supported → V.toInterp.Visible →
        (sat V.toInterp Assign.empty ψ ↔ ∃ U ∈ ts, HomLE U.toInterp V.toInterp)⟩

end Cascade.Language
