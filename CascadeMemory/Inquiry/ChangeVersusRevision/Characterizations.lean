import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Views.Separation
import CascadeMemory.Organization.Occupancy.Replacement.RepairVersusReplacement
import Mathlib.Data.Set.Card

open Cascade.Inquiry.ChangeVersusRevision (before lawful present)


/-!
# Exact conditions for change, separation and replacement

* Change explains every narrowing that revision explains iff the law is reflexive (`change_explains_revision_iff_refl`),
  and the present determines the effect of every later ground about the past iff the law is backward-deterministic
  (`present_sufficient_iff`).
* Finitely many views that separate the attributions within a finite `S` have at least `|S|` local values in all
  (`separates_card`).
* With at least one role and nontrivial conditions, configurations that agree in role state now and after every single
  repair or installation are equal (`one_step_separates`); under repairs alone a constituent in no role is invisible
  (`shelf_invisible_under_repairs`).
* Role-addressed repair does not commute with installation (`repairRole_install_not_comm`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem change_explains_revision_iff_refl (τ : W → W → Prop) :
    (∀ A B : Set W, (∃ φ, revise A φ = B) → ∃ φ, update τ A φ = B) ↔ ∀ w, τ w w := by
  constructor
  · intro h w
    obtain ⟨φ, hφ⟩ := h {w} {w} ⟨{w}, by simp [revise]⟩
    have : w ∈ update τ {w} φ := by rw [hφ]; rfl
    obtain ⟨⟨v, hv, ht⟩, -⟩ := this
    rw [Set.mem_singleton_iff] at hv
    subst hv; exact ht
  · rintro hr A B ⟨φ, rfl⟩
    refine ⟨A ∩ φ, ?_⟩
    ext w
    constructor
    · intro hw; exact hw.2
    · intro hw; exact ⟨⟨w, hw.1, hr w⟩, hw⟩

theorem revise_union (A B φ : Set W) : revise (A ∪ B) φ = revise A φ ∪ revise B φ :=
  Set.union_inter_distrib_right A B φ

theorem present_sufficient_iff (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w v w' hw hv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have := h {(w, w')} {(v, w')} (by simpa [lawful] using hw) (by simpa [lawful] using hv) hp {w}
    have hm : w' ∈ present ({(w, w')} ∩ before {w}) := ⟨(w, w'), ⟨rfl, rfl⟩, rfl⟩
    rw [this] at hm
    obtain ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩ := hm
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
    simp only [before, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
    rw [hab.1] at ha; exact ha.symm
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) ⊆ present (H' ∩ before ψ) := by
      intro H H' hH hH' hp ψ x hx
      obtain ⟨⟨w, w'⟩, ⟨hwH, hwψ⟩, rfl⟩ := hx
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e : w = v := hb w v _ (hH hwH) (hH' hvH)
      subst e
      exact ⟨(w, w''), ⟨hvH, hwψ⟩, rfl⟩
    intro H H' hH hH' hp ψ
    exact Set.Subset.antisymm (key H H' hH hH' hp ψ) (key H' H hH' hH hp.symm ψ)

theorem Table.onlyBook_not_backward :
    ¬ ∀ w v w' : Examples.BookTable.C,
      Examples.BookTable.onlyBook w w' → Examples.BookTable.onlyBook v w' → w = v := by
  intro h
  have := h (true, false) (false, false) (true, false) rfl rfl
  simp at this

end Cascade.Inquiry.ChangeVersusRevision

namespace Cascade.Organization.Views

variable {W ι : Type} {L : ι → Type}

theorem isolating_injects (S : Set W) (v : ∀ i, W → L i) (h : ∀ w ∈ S, Isolates S v w) :
    ∃ f : S → Σ i, L i, Function.Injective f := by
  choose c hc using h
  refine ⟨fun w => ⟨c w.1 w.2, v (c w.1 w.2) w.1⟩, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  obtain ⟨hi, hv⟩ := Sigma.mk.inj_iff.mp hxy
  simp only at hi hv
  have e : v (c y hy) x = v (c y hy) y := by
    have := hv; revert this; rw [hi]; intro e; exact eq_of_heq e
  exact Subtype.ext (hc y hy x hx e)

theorem separates_card [Finite ι] [∀ i, Finite (L i)] (S : Set W)
    (v : ∀ i, W → L i) (h : Separates S v) : S.ncard ≤ Nat.card (Σ i, L i) := by
  obtain ⟨f, hf⟩ := isolating_injects S v ((separates_iff_isolating S v).mp h)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

end Cascade.Organization.Views

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

theorem repairRole_install_not_comm :
    repairRole () true (install () 1 Examples.Pump.start) ≠ install () 1 (repairRole () true Examples.Pump.start) := by
  intro h
  have := congrArg (fun σ : Examples.Pump.Cfg => σ.cond 0) h
  simp [repairRole, repair, install, Examples.Pump.start] at this

theorem one_step_separates [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) (h0 : roleState σ = roleState σ')
    (hrep : ∀ k v, roleState (repair k v σ) = roleState (repair k v σ'))
    (hins : ∀ r k, roleState (install r k σ) = roleState (install r k σ')) : σ = σ' := by
  have hc : σ.cond = σ'.cond := by
    funext k
    have := congrFun (hins r₀ k) r₀
    simpa [roleState, install] using this
  have ho : σ.occ = σ'.occ := by
    funext r
    by_contra hne
    obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
    have h1 := congrFun (hrep (σ.occ r) v) r
    have h2 := congrFun h0 r
    simp only [roleState, repair, Function.comp, Function.update_self] at h1 h2
    rw [Function.update_of_ne (Ne.symm hne), ← hc] at h1
    rw [← hc] at h2
    exact hv (h2.trans h1.symm).symm
  cases σ; cases σ'; simp_all

/-- Run a sequence of constituent repairs. -/
def runRepairs [DecidableEq K] (σ : Config R K V) (w : List (K × V)) : Config R K V :=
  w.foldl (fun s kv => repair kv.1 kv.2 s) σ

theorem shelf_invisible_under_repairs [DecidableEq K] (σ σ' : Config R K V)
    (ho : σ.occ = σ'.occ) (hc : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r))
    (w : List (K × V)) : roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil =>
    funext r; have := hc r
    simp only [runRepairs, roleState, List.foldl, Function.comp]; rw [← ho]; exact this
  | cons kv w ih =>
    apply ih (repair kv.1 kv.2 σ) (repair kv.1 kv.2 σ') (by simp [repair, ho])
    intro r
    simp only [repair]
    by_cases h : σ.occ r = kv.1
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hc r

theorem Pump.repaired_replaced_occ_ne : Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ := by
  intro h
  have := congrFun h ()
  simp [Examples.Pump.repaired, Examples.Pump.replaced, repair, install, Examples.Pump.start] at this

end Cascade.Organization.Occupancy.Replacement
