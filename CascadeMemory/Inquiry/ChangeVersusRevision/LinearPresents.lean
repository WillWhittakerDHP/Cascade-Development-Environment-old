import CascadeMemory.Histories.Records.Retention
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Which grounds about the past a linear reading of the present settles

Let the present be `A w` for the past `w`, with the past in a submodule `P`, and let it be read through a linear `C`.  The
reading determines the effect of every level set of an affine map `g + b` of the past iff `ker (C ∘ A) ⊓ P ≤ ker g`
(`linear_reading_sufficient_iff`); the fully read present is `C = id`.  The inclusion says that `g` on `P` is a linear
function of the reading on the attained values (`ker_inf_le_ker_iff_exists`).  Over a field that function extends to the
whole space (`Observation.Recovery.exists_linear_recovery_on_iff`); over a ring it need not (`no_linear_extension`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open Histories.Records

variable {S M M' N Y : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  [AddCommGroup N] [Module S N] [AddCommGroup Y] [Module S Y]

theorem linear_reading_sufficient_iff (A : M →ₗ[S] M') (C : M' →ₗ[S] Y) (g : M →ₗ[S] N) (b : N) (P : Submodule S M) :
    (∀ c, ∀ H H' : Set (M × M'), Admissible (fun w w' => w' = A w) P H → Admissible (fun w w' => w' = A w) P H' →
        R C H = R C H' →
          R C (adm {w | g w + b = c} H) = R C (adm {w | g w + b = c} H')) ↔
      LinearMap.ker (C ∘ₗ A) ⊓ P ≤ LinearMap.ker g := by
  simp only [reading_congr_iff]
  constructor
  · rintro h x ⟨hx, hP⟩
    simpa using h b 0 x ⟨hP, _, rfl, hx⟩ 0 ⟨P.zero_mem, _, rfl, by simp⟩
  · rintro h c _ x ⟨hx, _, rfl, rfl⟩ y ⟨hy, _, rfl, e⟩
    have : g (x - y) = 0 := h ⟨by simp [e], P.sub_mem hx hy⟩
    rw [map_sub, sub_eq_zero] at this
    simp [this]

theorem ker_inf_le_ker_iff_exists (A : M →ₗ[S] M') (g : M →ₗ[S] N) (P : Submodule S M) :
    LinearMap.ker A ⊓ P ≤ LinearMap.ker g ↔
      ∃ h : P.map A →ₗ[S] N, ∀ p : P, h ⟨A p, Submodule.mem_map_of_mem p.2⟩ = g p := by
  constructor
  · intro h
    have hk : LinearMap.ker (A.submoduleMap P) ≤ LinearMap.ker (g.domRestrict P) := fun p hp =>
      h ⟨congrArg Subtype.val hp, p.2⟩
    let e := (A.submoduleMap P).quotKerEquivOfSurjective (A.submoduleMap_surjective P)
    refine ⟨(Submodule.liftQ _ _ hk) ∘ₗ e.symm.toLinearMap, fun p => ?_⟩
    have : e.symm ⟨A p, Submodule.mem_map_of_mem p.2⟩ = Submodule.Quotient.mk p := e.symm_apply_eq.2 rfl
    simp [this]
  · rintro ⟨h, hh⟩ x ⟨hx, hP⟩
    have e : (⟨A x, Submodule.mem_map_of_mem hP⟩ : P.map A) = 0 := Subtype.ext hx
    exact (hh ⟨x, hP⟩).symm.trans (by rw [e, map_zero])

theorem no_linear_extension :
    let A : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id
    LinearMap.ker A ≤ LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∧ ¬ ∃ d : ℤ →ₗ[ℤ] ℤ, d ∘ₗ A = LinearMap.id := by
  refine ⟨fun x hx => by simpa using hx, fun ⟨d, hd⟩ => ?_⟩
  have := LinearMap.congr_fun hd 1
  have h2 : d 2 = 2 * d 1 := by simpa using d.map_smul 2 1
  have h1 : d 2 = 1 := by simpa using this
  omega

end Cascade.Inquiry.ChangeVersusRevision
