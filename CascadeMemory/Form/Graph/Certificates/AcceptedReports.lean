import CascadeMemory.Form.Graph.Certificates.CutsAndBundlesLimits

/-!
# What has to be kept while reports are accepted and sources withdrawn

`o` is any observation of an installation: its reachability relation, or its bounded one. After any sequence
of acceptances and withdrawals, of sources and of reports, the installations left are those the sources in
force allow and the reports in force accept. So the state is the set `A` of sources, the list `l` of
reports, and a family `M A`; when reports can be withdrawn it is enough to keep `l` as well. `image_exact_iff`, at every
`A`, then says what of the families has to be kept for a class `Ψ` of questions: for all questions it is
exactly `A ↦ o '' M A`. For certified disconnection it is the profile, up to the relations that join no pair
asked about.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

/-- Necessary answers are the case of negated questions. -/
theorem image_exact_iff {I R : Type*} (o : I → R) (Ψ : Set (R → Prop)) (M M' : Set I) :
    (∀ l : List (R → Prop), ∀ ψ ∈ Ψ, (∃ G ∈ M, (∀ φ ∈ l, φ (o G)) ∧ ψ (o G)) ↔
      ∃ G ∈ M', (∀ φ ∈ l, φ (o G)) ∧ ψ (o G)) ↔
      ∀ ρ, (∃ ψ ∈ Ψ, ψ ρ) → (ρ ∈ o '' M ↔ ρ ∈ o '' M') := by
  constructor
  · rintro h ρ ⟨ψ, hψ, hρ⟩
    have := h [(· = ρ)] ψ hψ
    simp only [List.mem_singleton, forall_eq] at this
    exact ⟨fun ⟨G, hG, e⟩ => let ⟨G', hG', e', _⟩ := this.1 ⟨G, hG, e, e ▸ hρ⟩; ⟨G', hG', e'⟩,
      fun ⟨G, hG, e⟩ => let ⟨G', hG', e', _⟩ := this.2 ⟨G, hG, e, e ▸ hρ⟩; ⟨G', hG', e'⟩⟩
  · intro h l ψ hψ
    constructor <;> rintro ⟨G, hG, hl, hp⟩
    · obtain ⟨G', hG', e⟩ := (h _ ⟨ψ, hψ, hp⟩).1 ⟨G, hG, rfl⟩
      exact ⟨G', hG', e ▸ ⟨hl, hp⟩⟩
    · obtain ⟨G', hG', e⟩ := (h _ ⟨ψ, hψ, hp⟩).2 ⟨G, hG, rfl⟩
      exact ⟨G', hG', e ▸ ⟨hl, hp⟩⟩

variable {V : Type*}

theorem exists_cert_iff_profile (Gs : Set (Set (V × V))) (s t : V) :
    (∃ I, Cert (fun (F : Gs) x y => (x, y) ∈ F.1) s t I) ↔ ∀ ρ ∈ Profile Gs, ¬ ρ s t := by
  rw [exists_cert_iff]
  simp only [Subtype.forall, Profile, Set.forall_mem_image]
  rfl

theorem fixed_cut_iff_profile (Gs : Set (Set (V × V))) (s t : V) :
    (∃ S : Set V, s ∈ S ∧ t ∉ S ∧ ∀ F ∈ Gs, ∀ x y, (x, y) ∈ F → x ∈ S → y ∈ S) ↔
      ¬ ReflTransGen (fun x y => ∃ ρ ∈ Profile Gs, ρ x y) s t := by
  have h := fixed_cut_iff (fun (F : Gs) x y => (x, y) ∈ F.1) s t
  simp only [Subtype.forall] at h
  rw [h, not_iff_not]
  constructor
  · exact fun hr => ReflTransGen.mono (fun _ _ ⟨F, e⟩ => ⟨_, ⟨F, F.2, rfl⟩, .single e⟩) _ _ hr
  · refine fun hr => reflTransGen_closed ?_ _ _ hr
    rintro x y ⟨_, ⟨F, hF, rfl⟩, e⟩
    exact ReflTransGen.mono (fun _ _ e => ⟨⟨F, hF⟩, e⟩) _ _ e

/-- `Q` are the pairs asked about. With all pairs, and `V` nonempty, the condition is
`Profile Gs = Profile Gs'`; with the pairs of distinct ends it leaves open whether some installation joins no two vertices. -/
theorem cert_exact_iff_profile (Q : Set (V × V)) (Gs Gs' : Set (Set (V × V))) :
    (∀ l, ∀ q ∈ Q, (∃ I, Cert (fun (F : acceptAll l Gs) x y => (x, y) ∈ F.1) q.1 q.2 I) ↔
      ∃ I, Cert (fun (F : acceptAll l Gs') x y => (x, y) ∈ F.1) q.1 q.2 I) ↔
      ∀ ρ : V → V → Prop, (∃ q ∈ Q, ρ q.1 q.2) → (ρ ∈ Profile Gs ↔ ρ ∈ Profile Gs') := by
  have h := image_exact_iff (Reach (V := V)) ((fun q ρ => ρ q.1 q.2) '' Q) Gs Gs'
  simp only [Set.forall_mem_image, Set.exists_mem_image] at h
  refine Iff.trans (forall_congr' fun l => forall₂_congr fun q _ => ?_) h
  rw [exists_cert_iff_profile, exists_cert_iff_profile, profile_acceptAll, profile_acceptAll]
  refine Iff.trans ?_ not_iff_not
  simp [Profile]

/-- `0 → 1 → 2`, where source `0` forbids the edge `1 → 2` and source `1` forbids the two edges together. -/
def edgeOrPair : Set (Set (Fin 3 × Fin 3) × Set (Fin 2)) := {({(1, 2)}, {0}), (B3, {1})}

/-- Withdrawing source `0` keeps `0` cut off from `2` in every installation but leaves no common cut. -/
theorem withdrawal_loses_fixed_cut :
    (∃ S : Set (Fin 3), 0 ∈ S ∧ 2 ∉ S ∧
        ∀ F ∈ Models B3 edgeOrPair Set.univ, ∀ x y, (x, y) ∈ F → x ∈ S → y ∈ S) ∧
      (∀ F ∈ Models B3 edgeOrPair withdrawn, ¬ Reach F 0 2) ∧
      ¬ ∃ S : Set (Fin 3), 0 ∈ S ∧ 2 ∉ S ∧
        ∀ F ∈ Models B3 edgeOrPair withdrawn, ∀ x y, (x, y) ∈ F → x ∈ S → y ∈ S := by
  have h1 : ({(1, 2)} : Set (Fin 3 × Fin 3)) ∈ active edgeOrPair Set.univ := ⟨{0}, by simp [edgeOrPair]⟩
  have h2 : active edgeOrPair withdrawn = {B3} := by
    ext B
    simp [active, edgeOrPair, withdrawn, Set.inter_nonempty, or_and_right, exists_or]
  refine ⟨⟨{0, 1}, by simp, by simp, fun F hF x y e hx => ?_⟩, fun F hF h => ?_, ?_⟩
  · obtain h | h := hF.1 e <;> cases h
    · simp
    · exact absurd (Set.singleton_subset_iff.2 e) (hF.2 _ h1)
  · obtain ⟨e, he, heF⟩ := (allowedBy_singleton _ _).1 (h2 ▸ hF.2)
    obtain rfl | rfl := he
    · refine absurd (rtg_invariant {v | v = 0} (fun x y e hx => ?_) h rfl) (by decide : ¬ (2 : Fin 3) = 0)
      obtain h | h := hF.1 e <;> cases h
      exacts [absurd e heF, absurd hx (by decide)]
    · refine rtg_invariant {v | v ≠ 2} (fun x y e hx => ?_) h (by decide : (0 : Fin 3) ≠ 2) rfl
      obtain h | h := hF.1 e <;> cases h
      exacts [(by decide : (1 : Fin 3) ≠ 2), absurd e heF]
  · rintro ⟨S, h0, h2', hc⟩
    have mem : ∀ e ∈ B3, {e} ∈ Models B3 edgeOrPair withdrawn := fun e he =>
      ⟨Set.singleton_subset_iff.2 he, h2 ▸ singleton_allowed subset_rfl e⟩
    exact h2' (hc _ (mem (1, 2) (.inr rfl)) 1 2 rfl (hc _ (mem (0, 1) (.inl rfl)) 0 1 rfl h0))

end Cascade.Form.Graph.Certificates.CutsAndBundles
