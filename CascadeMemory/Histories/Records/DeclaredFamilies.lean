import CascadeMemory.Histories.Records.UnionSummaries
import CascadeMemory.Histories.Records.StepDetermination

/-!
# Which criteria survive on a declared class of families

The criteria for the reading and for the joint record were found by comparing small families.  They keep their force on
any class that contains these: the reading criterion on a class of admissible attributions that contains the
admissible singletons (`reading_congr_iff_of_singletons`), and the step criterion on a class that contains the
families of one or two histories, where determination implies determination over the finite families, that is,
monotonicity in the type (`StepDet.finite_of_pairs`; with finite types all these are equivalent, by
`stepDet_univ_iff_finite` and `StepDet.mono`).  For admission and withdrawal nothing depends on the class, since
`opEquiv_iff_grounds` compares two families at a time.

Other classes consist of the unions of given blocks: the attributions that keep every lawful continuation of the pasts
they allow, or the families reachable from arbitrary initial ones.  There the step criterion is one of blocks: whatever
combination a block satisfies after the step, it satisfies some combination before it that no block satisfies at the
same reading without satisfying the first after the step (`stepDet_unions_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set

section Reading
variable {X Z Y : Type*}

theorem reading_congr_iff_of_singletons (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Records.Admissible τ A₀ H) (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · rintro h y x₁ ⟨hx₁, z₁, ht₁, rfl⟩ x₂ ⟨hx₂, z₂, ht₂, hz⟩
    rw [← mem_R_adm_singleton v ψ x₁ z₁, ← mem_R_adm_singleton v ψ x₂ z₂, hz,
      h _ (h₁ x₁ hx₁ z₁ ht₁) _ (h₁ x₂ hx₂ z₂ ht₂) (by simp [R, hz])]
  · exact fun h H hH H' hH' => (reading_congr_iff τ A₀ v ψ).2 h H H' (h𝒞 H hH) (h𝒞 H' hH')

end Reading

variable {Hist X Y Y' Z Z' : Type*}

theorem D_insert_of_typeOf_subset {v : Hist → Y} {Ψ : Set (Set Hist)} {H : Set Hist} {h k : Hist} (hk : k ∈ H)
    (hv : v k = v h) (hT : typeOf Ψ h ⊆ typeOf Ψ k) : D v Ψ (insert h H) = D v Ψ H := by
  funext y
  ext F
  refine ⟨?_, fun ⟨hF, x, hx, hs⟩ => ⟨hF, x, mem_insert_of_mem h hx, hs⟩⟩
  rintro ⟨hF, x, rfl | hx, hy, hs⟩
  · exact ⟨hF, k, hk, hv.trans hy, fun ψ hψ => (hT ⟨hF hψ, hs ψ hψ⟩).2⟩
  · exact ⟨hF, x, hx, hy, hs⟩

variable {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {w : Z → Y} {Ψ : Set (Set Hist)}

theorem StepDet.finite_of_pairs {𝒞 : Set (Set Hist)} (h𝒞 : ∀ h h', {h, h'} ∈ 𝒞) (hd : StepDet 𝒞 fin σ v' w Ψ) :
    StepDet {H | H.Finite} fin σ v' w Ψ := by
  refine (stepDet_finite_iff_monotone fin σ v' w Ψ).2 fun h k y' hw hT ⟨z, hz⟩ => ?_
  have hm : ∅ ∈ D' fin σ v' Ψ {h, k} y' := ⟨by simp, h, mem_insert h _, z, hz.1, hz.2, by simp⟩
  rw [hd _ (h𝒞 h k) _ (pair_eq_singleton k ▸ h𝒞 k k) (D_insert_of_typeOf_subset rfl hw.symm hT)] at hm
  obtain ⟨-, _, rfl, z, hz, hz', -⟩ := hm
  exact ⟨z, hz, hz'⟩

theorem stepDet_unions_iff (B : X → Set Hist) (A : Set X) :
    StepDet {H | ∃ G ⊆ A, ⋃ x ∈ G, B x = H} fin σ v' w Ψ ↔
      ∀ x ∈ A, ∀ y' F, F ∈ D' fin σ v' Ψ (B x) y' → ∃ y, ∃ E ∈ D (w ∘ fin) Ψ (B x) y,
        ∀ x' ∈ A, E ∈ D (w ∘ fin) Ψ (B x') y → F ∈ D' fin σ v' Ψ (B x') y' := by
  have key := iUnion_determines_iff (fun x => {p : Y × _ | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1})
    (fun x => {p : Y' × _ | p.2 ∈ D' fin σ v' Ψ (B x) p.1}) A
  rw [exists_factor_iff (· ⊆ A)] at key
  have h₁ (G G' : Set X) : D (w ∘ fin) Ψ (⋃ x ∈ G, B x) = D (w ∘ fin) Ψ (⋃ x ∈ G', B x) ↔
      ⋃ x ∈ G, {p : Y × _ | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1} = ⋃ x ∈ G', {p | p.2 ∈ D (w ∘ fin) Ψ (B x) p.1} := by
    simp only [funext_iff, Set.ext_iff, Prod.forall]
    refine forall₂_congr fun y F => iff_congr ?_ ?_ <;> simp [D] <;> grind
  have h₂ (G G' : Set X) : D' fin σ v' Ψ (⋃ x ∈ G, B x) = D' fin σ v' Ψ (⋃ x ∈ G', B x) ↔
      ⋃ x ∈ G, {p : Y' × _ | p.2 ∈ D' fin σ v' Ψ (B x) p.1} = ⋃ x ∈ G', {p | p.2 ∈ D' fin σ v' Ψ (B x) p.1} := by
    simp only [funext_iff, Set.ext_iff, Prod.forall]
    refine forall₂_congr fun y F => iff_congr ?_ ?_ <;> simp [D'] <;> grind
  trans ∀ G G', G ⊆ A → G' ⊆ A → D (w ∘ fin) Ψ (⋃ x ∈ G, B x) = D (w ∘ fin) Ψ (⋃ x ∈ G', B x) →
      D' fin σ v' Ψ (⋃ x ∈ G, B x) = D' fin σ v' Ψ (⋃ x ∈ G', B x)
  · exact ⟨fun h G G' hG hG' => h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩,
      by rintro h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩; exact h G G' hG hG'⟩
  · simp only [h₁, h₂]
    refine key.trans (forall₂_congr fun x _ => ?_)
    simp only [Prod.forall, not_subset, Prod.exists, mem_iUnion, mem_ofPred_eq, not_exists, exists_prop, not_and,
      and_imp]
    refine forall₂_congr fun y' F => imp_congr_right fun _ => exists₂_congr fun y E => and_congr_right fun _ =>
      forall₂_congr fun x' _ => ?_
    tauto

end Cascade.Histories.Records
