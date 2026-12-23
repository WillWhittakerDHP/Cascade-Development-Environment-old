import CascadeMemory.ChoiceSystem.Predecessor.FiniteReach
import CascadeMemory.ChoiceSystem.Simulation.FreshState
import CascadeMemory.ChoiceSystem.Simulation.RestrictionsAndRanks

/-!
# Transports of viability

* A permutation of the states that preserves admission and the predecessor is a simulation in both
  directions.
* A map to another system that is a simulation in both directions determines the kernel.
* The simulations from the adjoined self-loop alone are the post-fixed sets.
* For one start less than a simulation is needed: one choice at each state related to a set containing
  that start, with responses again related to the set, and no more (`mem_V_confine_image_iff`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor Restrictions

variable {S C : Type} (M : ChoiceSys S C)

theorem symmetry_isSimFull (g : S ≃ S) (ha : g '' M.adm = M.adm)
    (hP : ∀ D, P M (g '' D) = g '' P M D) :
    (IsSimFull M (fun x y => y = g x) ∧ AdmPres M fun x y => y = g x) ∧
      IsSimFull M (fun x y => y = g.symm x) ∧ AdmPres M fun x y => y = g.symm x := by
  have key : ∀ g : S ≃ S, g '' M.adm = M.adm → (∀ D, P M (g '' D) = g '' P M D) →
      IsSimFull M (fun x y => y = g x) ∧ AdmPres M fun x y => y = g x := by
    refine fun g ha hP => ⟨?_, ?_⟩
    · rintro x _ rfl hx c hc
      obtain ⟨-, c', hc', hr⟩ := (hP (M.resp x c)).ge ⟨x, ⟨hx, c, hc, subset_rfl⟩, rfl⟩
      exact ⟨c', hc', fun y hy => let ⟨x', hx', e⟩ := hr hy; ⟨x', hx', e.symm⟩⟩
    · rintro x _ rfl hx
      exact ha.le ⟨x, hx, rfl⟩
  refine ⟨key g ha hP, key g.symm ?_ fun D => ?_⟩
  · conv_lhs => rw [← ha, g.symm_image_image]
  · conv_rhs => rw [← g.image_symm_image D, hP, g.symm_image_image]

theorem V_eq_preimage {T D : Type} (N : ChoiceSys T D) (d : S → T)
    (hadm : ∀ s, s ∈ M.adm ↔ d s ∈ N.adm)
    (forth : ∀ s ∈ M.adm, ∀ c, M.en s c → ∃ c', N.en (d s) c' ∧ N.resp (d s) c' ⊆ d '' M.resp s c)
    (back : ∀ s ∈ M.adm, ∀ c', N.en (d s) c' → ∃ c, M.en s c ∧ d '' M.resp s c ⊆ N.resp (d s) c') :
    V M = d ⁻¹' V N := by
  refine Set.Subset.antisymm (Set.image_subset_iff.1 ((P N).le_gfp ?_)) ((P M).le_gfp ?_)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge hs
    obtain ⟨c', hc', h⟩ := forth s ha c hc
    exact ⟨(hadm s).1 ha, c', hc', h.trans (Set.image_mono hr)⟩
  · intro s hs
    obtain ⟨ha, c', hc', hr⟩ := (P N).map_gfp.ge hs
    obtain ⟨c, hc, h⟩ := back s ((hadm s).2 ha) c' hc'
    exact ⟨(hadm s).2 ha, c, hc, Set.image_subset_iff.1 (h.trans hr)⟩

theorem sim_star_section {R : Option S → Option S → Prop} (hR : IsSim (star M) R)
    (ha : AdmPres (star M) R) : {s | R none (some s)} ⊆ P M {s | R none (some s)} := by
  intro s hs
  obtain ⟨_ | c, hc, h⟩ := hR none (some s) hs trivial none trivial
    (Set.singleton_subset_iff.2 trivial) ⟨none, rfl⟩
  · exact hc.elim
  · refine ⟨ha _ _ hs trivial, c, hc, fun t ht => ?_⟩
    obtain ⟨_, rfl, h⟩ := h (some t) ⟨t, ht, rfl⟩
    exact h

theorem isSim_star_iff (D : Set S) :
    (IsSim (star M) (fun a b => a = none ∧ ∃ v ∈ D, b = some v) ∧
      AdmPres (star M) fun a b => a = none ∧ ∃ v ∈ D, b = some v) ↔ D ⊆ P M D := by
  refine ⟨fun h => by simpa using sim_star_section M h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨rfl, v, hv, rfl⟩ _ (_ | c) hc _ _
    · obtain ⟨-, c, hc, hr⟩ := h hv
      refine ⟨some c, hc, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨none, rfl, rfl, w, hr hw, rfl⟩
    · exact hc.elim
  · rintro _ _ ⟨rfl, v, hv, rfl⟩ _
    exact (h hv).1

theorem V_confine_sub (R : Set S) : V (confine M R) ⊆ V M :=
  (P M).le_gfp fun _ hs => let ⟨ha, c, hc, h⟩ := (P (confine M R)).map_gfp.ge hs; ⟨ha.1, c, hc, h⟩

/-- For `x ∈ I` with `R x y`: `y` continues inside the states that `R` relates to `I` exactly when some
part of `R` that still relates `x` to `y` has, at every pair with first member in `I`, one choice all of
whose responses are again related to members of `I`. -/
theorem mem_V_confine_image_iff (R : S → S → Prop) {I : Set S} {x y : S} (hx : x ∈ I) (hxy : R x y) :
    y ∈ V (confine M {b | ∃ a ∈ I, R a b}) ↔ ∃ W ≤ R, W x y ∧ ∀ a ∈ I, ∀ b, W a b →
      b ∈ M.adm ∧ ∃ c, M.en b c ∧ ∀ b' ∈ M.resp b c, ∃ a' ∈ I, W a' b' := by
  constructor
  · refine fun hy => ⟨fun a b => R a b ∧ b ∈ V (confine M {b | ∃ a ∈ I, R a b}), fun _ _ h => h.1,
      ⟨hxy, hy⟩, fun a _ b hb => ?_⟩
    obtain ⟨h, c, hc, hr⟩ := (P (confine M _)).map_gfp.ge hb.2
    exact ⟨h.1, c, hc, fun b' hb' =>
      let ⟨a', ha', hR⟩ := (V_sub_adm _ (hr hb')).2; ⟨a', ha', hR, hr hb'⟩⟩
  · rintro ⟨W, hWR, hW, h⟩
    refine (P (confine M _)).le_gfp (a := {b | ∃ a ∈ I, W a b}) ?_ ⟨x, hx, hW⟩
    rintro b ⟨a, ha, hab⟩
    obtain ⟨hb, c, hc, hr⟩ := h a ha b hab
    exact ⟨⟨hb, a, ha, hWR _ _ hab⟩, c, hc, hr⟩

end Cascade.ChoiceSystem.Simulation
