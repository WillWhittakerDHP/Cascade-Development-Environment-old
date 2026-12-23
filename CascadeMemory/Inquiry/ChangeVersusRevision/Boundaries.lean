import CascadeMemory.Organization.Occupancy.Replacement.InstallBoundaries

/-!
# Boundary cases of change, revision and installation

* If the law is not reflexive, a change can fail to explain a narrowing that an admission explains, as the empty law
  shows (`change_explains_of_revision_fails_irrefl`); `change_explains_revision_iff_refl` says that reflexivity is
  sufficient and necessary.
* Under a revision that falls back on the new ground, any two disjoint grounds that are not both empty give different
  results in the two orders, from any starting attribution (`reviseFB_conflict_order_general`).
* With a role, two configurations are future-equivalent under installation alone iff they have the same conditions of
  the constituents and the same role state (`installs_future_equiv_iff`).
* Without a role, future equivalence under repair and installation is not equality (`repairInstall_needs_role`), and
  with trivial conditions constituent repairs do not show occupancy (`repairs_needs_nontrivial`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem change_explains_of_revision_fails_irrefl :
    (∃ φ, revise ({()} : Set Unit) φ = {()}) ∧
      ¬ ∃ φ, update (fun _ _ : Unit => False) ({()} : Set Unit) φ = {()} := by
  refine ⟨⟨Set.univ, by simp [revise]⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have : () ∈ update (fun _ _ : Unit => False) ({()} : Set Unit) φ := by rw [hφ]; rfl
  obtain ⟨⟨_, _, h⟩, -⟩ := this
  exact h

open Classical in
/-- Revision with a fallback: a ground that conflicts with the attribution takes its place. -/
noncomputable def reviseFB (A φ : Set W) : Set W := if (A ∩ φ).Nonempty then A ∩ φ else φ

theorem reviseFB_twice_disjoint (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅) :
    reviseFB (reviseFB A ψ) ψ' = ψ' := by
  have hsub : reviseFB A ψ ⊆ ψ := by
    unfold reviseFB; split_ifs
    · exact Set.inter_subset_right
    · exact le_rfl
  have : ¬ (reviseFB A ψ ∩ ψ').Nonempty := by
    rintro ⟨x, hx, hx'⟩
    have : x ∈ ψ ∩ ψ' := ⟨hsub hx, hx'⟩
    rw [hd] at this; exact this
  rw [reviseFB, if_neg this]

theorem reviseFB_conflict_order_general (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅)
    (hne : ψ.Nonempty ∨ ψ'.Nonempty) :
    reviseFB (reviseFB A ψ) ψ' ≠ reviseFB (reviseFB A ψ') ψ := by
  rw [reviseFB_twice_disjoint A ψ ψ' hd, reviseFB_twice_disjoint A ψ' ψ (by rw [Set.inter_comm]; exact hd)]
  intro h
  rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
  · have : x ∈ ψ ∩ ψ' := ⟨hx, h ▸ hx⟩
    rw [hd] at this; exact this
  · have : x ∈ ψ ∩ ψ' := ⟨h ▸ hx, hx⟩
    rw [hd] at this; exact this

end Cascade.Inquiry.ChangeVersusRevision

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

theorem runInstalls_cond [DecidableEq R] (σ : Config R K V) (w : List (R × K)) :
    (runInstalls σ w).cond = σ.cond := by
  induction w generalizing σ with
  | nil => rfl
  | cons rk w ih => exact ih (install rk.1 rk.2 σ)

/-- After any installation word, each role shows either the condition of some constituent read
from `cond`, or what it showed before. -/
theorem roleState_runInstalls [DecidableEq R] (σ : Config R K V) (w : List (R × K)) (r : R) :
    (∃ k, (runInstalls σ w).occ r = k ∧ roleState (runInstalls σ w) r = σ.cond k) := by
  exact ⟨_, rfl, by simp [roleState, runInstalls_cond]⟩

/-- Occupancy beyond what the role state shows is forgotten.  `Nonempty R` cannot be dropped
(`install_no_role_trivial`, `installs_no_roles`). -/
theorem installs_future_equiv_iff [DecidableEq R] [Nonempty R] (σ σ' : Config R K V) :
    (∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) ↔
      σ.cond = σ'.cond ∧ roleState σ = roleState σ' := by
  constructor
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    refine ⟨?_, h []⟩
    funext k
    have := congrFun (h [(r₀, k)]) r₀
    simpa [runInstalls, roleState, install] using this
  · rintro ⟨hc, h0⟩ w
    induction w generalizing σ σ' with
    | nil => exact h0
    | cons rk w ih =>
      apply ih (install rk.1 rk.2 σ) (install rk.1 rk.2 σ') hc
      funext r
      simp only [roleState, install, Function.comp_apply, Function.update_apply]
      split_ifs
      · rw [hc]
      · exact congrFun h0 r

/-- Without a role, {repair, install} future equivalence is not equality. -/
theorem repairInstall_needs_role :
    let σ : Config Empty Bool Bool := ⟨Empty.elim, fun _ => false⟩
    let σ' : Config Empty Bool Bool := ⟨Empty.elim, fun _ => true⟩
    σ ≠ σ' ∧ ∀ w : List (RIOp Empty Bool Bool), roleState (runRI σ w) = roleState (runRI σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun r => r.elim⟩
  have := congrArg (fun s : Config Empty Bool Bool => s.cond true) h
  simp [σ, σ'] at this

/-- With trivial conditions, constituent repairs do not distinguish occupancy. -/
theorem repairs_needs_nontrivial :
    let σ : Config Unit Bool Unit := ⟨fun _ => false, fun _ => ()⟩
    let σ' : Config Unit Bool Unit := ⟨fun _ => true, fun _ => ()⟩
    σ.occ ≠ σ'.occ ∧ ∀ w : List (Bool × Unit), roleState (runRepairs σ w) = roleState (runRepairs σ' w) := by
  intro σ σ'
  refine ⟨fun h => ?_, fun w => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [σ, σ'] at this

end Cascade.Organization.Occupancy.Replacement
