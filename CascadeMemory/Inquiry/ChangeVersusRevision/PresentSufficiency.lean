import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Views.Separation
import CascadeMemory.Organization.Occupancy.Replacement.RepairVersusReplacement
import CascadeMemory.Inquiry.ChangeVersusRevision.Characterizations
import CascadeMemory.Inquiry.ChangeVersusRevision.PriorRestriction
import Mathlib.Algebra.Module.Submodule.Ker


/-!
# When the present suffices for grounds about the past, and what operations and views reveal

* **Sufficiency relative to a prior and to grounds.**  For a prior `A₀` and a family `Ψ`
  of grounds about the earlier time, the present determines the effect of every `ψ ∈ Ψ` over
  lawful history attributions with past in `A₀` iff every `ψ ∈ Ψ` is constant on each
  `A₀ ∩ pred τ w'` (`present_sufficient_on_grounds_iff`).  The case `A₀ = univ` is
  `present_sufficient_grounds_iff`; when `Ψ` holds all grounds the condition is backward determinism on `A₀`
  (`all_grounds_constant_iff`), as in `present_sufficient_on_iff` and `present_sufficient_iff`.  For a linear law
  `w' = A w` over any ring and the level sets of a linear `g` it is `ker A ≤ ker g` (`present_sufficient_linear_iff`),
  and `ker A ⊓ P ≤ ker g` on a submodule prior `P` (`present_sufficient_linear_on_iff`).
* **Operation classes.**  With nontrivial conditions, configurations are future-equivalent under constituent repairs
  alone iff they agree in occupancy and in the conditions of occupied constituents (`repairs_future_equiv_iff`); under
  role-addressed repairs alone, iff they agree in role state and in which roles share an occupant
  (`roleRepairs_future_equiv_iff`), so with one role iff they agree in role state
  (`one_role_roleRepairs_iff`); and under role-addressed repair and installation, if there is a role, iff they are equal
  (`roleInstall_future_equiv_iff`).
* **Views on `{00, 01, 10}`.**  The coordinate views neither separate nor glue there;
  on the free product they glue but do not separate; under the coupled law they separate but do
  not glue (`Views.coord_boundaries`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

/-- **Prior and grounds restricted, pointwise form.**  Over history attributions whose
past lies in the prior `A₀`, the present determines the effect of every ground in `Ψ` iff each
ground in `Ψ` has the same membership at any two `A₀`-predecessors of a common successor. -/
theorem present_sufficient_on_grounds_iff' (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ)) := by
  constructor
  · intro h ψ hψ w' w hw v hv htw htv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have hsw : ({(w, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htw, hw⟩
    have hsv : ({(v, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htv, hv⟩
    have e := h _ _ hsw hsv hp ψ hψ
    -- membership of `w'` in the two presents
    have mem : ∀ u : W, (w' ∈ present ({(u, w')} ∩ before ψ) ↔ u ∈ ψ) := by
      intro u
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        exact ha
      · intro hu; exact ⟨(u, w'), ⟨rfl, hu⟩, rfl⟩
    rw [← mem w, ← mem v, e]
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) ⊆ present (H' ∩ before ψ) := by
      intro H H' hH hH' hp ψ hψ x hx
      obtain ⟨⟨w, w'⟩, ⟨hwH, hwψ⟩, rfl⟩ := hx
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e := hb ψ hψ _ w (hH hwH).2 v (hH' hvH).2 (hH hwH).1 (hH' hvH).1
      exact ⟨(v, w''), ⟨hvH, e.mp hwψ⟩, rfl⟩
    intro H H' hH hH' hp ψ hψ
    exact Set.Subset.antisymm (key H H' hH hH' hp ψ hψ) (key H' H hH' hH hp.symm ψ hψ)

theorem present_sufficient_on_grounds_iff (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) := by
  rw [present_sufficient_on_grounds_iff']
  refine forall₂_congr fun ψ _ => forall_congr' fun w' => ?_
  rw [constant_on_iff]
  constructor
  · intro h w hw v hv; exact h w hw.1 v hv.1 hw.2 hv.2
  · intro h w hw v hv htw htv; exact h w ⟨hw, htw⟩ v ⟨hv, htv⟩

theorem present_sufficient_grounds_iff (τ : W → W → Prop) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', pred τ w' ⊆ ψ ∨ pred τ w' ∩ ψ = ∅) := by
  have hb : before (Set.univ : Set W) = Set.univ := by ext h; simp [before]
  have e := present_sufficient_on_grounds_iff τ Set.univ Ψ
  simp only [hb, Set.inter_univ, Set.univ_inter] at e
  exact e

/-- With every ground demanded, Ψ-constancy on prior-restricted predecessor sets is
backward determinism on the prior. -/
theorem all_grounds_constant_iff (τ : W → W → Prop) (A₀ : Set W) :
    (∀ ψ ∈ (Set.univ : Set (Set W)), ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' →
        (w ∈ ψ ↔ v ∈ ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w hw v hv w' htw htv
    exact ((h {w} trivial w' w hw v hv htw htv).mp rfl).symm
  · intro h ψ _ w' w hw v hv htw htv
    rw [h w hw v hv w' htw htv]

namespace Examples.MagazineTable

/-- The magazine is on the table. -/
def magOn : Set BookTable.C := {w | w.2 = true}

/-- `onlyBook` is not backward-deterministic,
yet over *all* lawful history attributions the present determines the effect of the ground
"the magazine was on the table" (the magazine cannot move, so the ground is constant on every
predecessor set), while it does not for "the book was on the table". -/
theorem present_sufficient_magazine :
    (∀ H H' : Set (BookTable.C × BookTable.C),
        H ⊆ lawful BookTable.onlyBook → H' ⊆ lawful BookTable.onlyBook → present H = present H' →
        ∀ ψ ∈ ({magOn} : Set (Set BookTable.C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) ∧
      ¬ (∀ H H' : Set (BookTable.C × BookTable.C), H ⊆ lawful BookTable.onlyBook → H' ⊆ lawful BookTable.onlyBook →
        present H = present H' →
        ∀ ψ ∈ ({BookTable.bookOn} : Set (Set BookTable.C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) := by
  constructor
  · rw [present_sufficient_grounds_iff]
    intro ψ hψ w'
    rw [Set.mem_singleton_iff] at hψ; subst hψ
    rw [constant_on_iff]
    intro w hw v hv
    simp only [pred, BookTable.onlyBook, Set.mem_ofPred_eq] at hw hv
    simp only [magOn, Set.mem_ofPred_eq, ← hw, ← hv]
  · rw [present_sufficient_grounds_iff]
    intro h
    have := (constant_on_iff _ _).mp (h BookTable.bookOn rfl (true, false)) (true, false) rfl
      (false, false) rfl
    simp [BookTable.bookOn] at this

end Examples.MagazineTable

/-! ### The linear instance -/

section Linear

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The law given by a linear endomorphism: `w'` follows `w` iff `w' = A w`. -/
def graph (A : M →ₗ[R] M) : M → M → Prop := fun w w' => w' = A w

/-- The grounds "`g` takes value `c`", one for each `c`. -/
def levelSets (g : M →ₗ[R] N) : Set (Set M) := Set.range fun c => g ⁻¹' {c}

/-- Level sets of `g` are constant on the `P`-restricted predecessor sets of `A` iff
`P ∩ ker A ⊆ ker g`. -/
theorem levelSets_constant_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) (P : Submodule R M) :
    (∀ ψ ∈ levelSets g, ∀ w', ∀ w ∈ (P : Set M), ∀ v ∈ (P : Set M), graph A w w' →
        graph A v w' → (w ∈ ψ ↔ v ∈ ψ)) ↔
      LinearMap.ker A ⊓ P ≤ LinearMap.ker g := by
  constructor
  · intro h x ⟨hxA, hxP⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hxA
    rw [LinearMap.mem_ker]
    have := h (g ⁻¹' {0}) ⟨0, rfl⟩ 0 x hxP 0 P.zero_mem (by simp [graph, hxA])
      (by simp [graph])
    simpa using this
  · rintro h ψ ⟨c, rfl⟩ w' w hw v hv htw htv
    simp only [graph] at htw htv
    have hk : w - v ∈ LinearMap.ker A ⊓ P :=
      ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ← htw, ← htv, sub_self],
        P.sub_mem hw hv⟩
    have hg := h hk
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hg]

theorem present_sufficient_linear_on_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) (P : Submodule R M) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) ∩ before (P : Set M) →
        H' ⊆ lawful (graph A) ∩ before (P : Set M) → present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ⊓ P ≤ LinearMap.ker g := by
  rw [present_sufficient_on_grounds_iff', levelSets_constant_iff]

theorem present_sufficient_linear_iff (A : M →ₗ[R] M) (g : M →ₗ[R] N) :
    (∀ H H' : Set (M × M), H ⊆ lawful (graph A) → H' ⊆ lawful (graph A) →
        present H = present H' →
        ∀ ψ ∈ levelSets g, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      LinearMap.ker A ≤ LinearMap.ker g := by
  have e := present_sufficient_linear_on_iff A g ⊤
  have hb : before ((⊤ : Submodule R M) : Set M) = Set.univ := by ext h; simp [before]
  simp only [hb, Set.inter_univ, inf_top_eq] at e
  exact e

end Linear

end Cascade.Inquiry.ChangeVersusRevision

/-! ## Operation classes on configurations -/

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

/-! ### Constituent-addressed repairs alone -/

/-- `←` is `shelf_invisible_under_repairs`, for which `V` may be trivial; `→` says that this summary is the coarsest
sufficient one. -/
theorem repairs_future_equiv_iff [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V) :
    (∀ w : List (K × V), roleState (runRepairs σ w) = roleState (runRepairs σ' w)) ↔
      σ.occ = σ'.occ ∧ ∀ r, σ.cond (σ.occ r) = σ'.cond (σ.occ r) := by
  constructor
  · intro h
    have h0 : ∀ r, σ.cond (σ.occ r) = σ'.cond (σ'.occ r) := fun r => congrFun (h []) r
    have ho : σ.occ = σ'.occ := by
      funext r
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
      have h1 := congrFun (h [(σ.occ r, v)]) r
      simp only [runRepairs, List.foldl, roleState, repair, Function.comp_apply,
        Function.update_self] at h1
      rw [Function.update_of_ne (Ne.symm hne), ← h0] at h1
      exact hv h1
    refine ⟨ho, fun r => ?_⟩
    have := h0 r; rw [← ho] at this; exact this
  · rintro ⟨ho, hc⟩ w
    exact shelf_invisible_under_repairs σ σ' ho hc w

/-- Constituent-addressed repairs alone distinguish occupancy. -/
theorem repairs_distinguish_occupancy [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V)
    (h : σ.occ ≠ σ'.occ) :
    ∃ w : List (K × V), roleState (runRepairs σ w) ≠ roleState (runRepairs σ' w) := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h ((repairs_future_equiv_iff σ σ').mp hc).1

/-! ### Role-addressed repairs alone -/

/-- Run a sequence of role-addressed repairs. -/
def runRoleRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) : Config R K V :=
  w.foldl (fun s rv => repairRole rv.1 rv.2 s) σ

/-- **Translation for role-addressed repairs**: a role-addressed repair sequence is the
constituent-addressed sequence obtained by reading each role's occupant in the *initial*
configuration (repairs never change occupancy, so the initial occupancy is the whole record). -/
theorem runRoleRepairs_eq_runRepairs [DecidableEq K] (σ : Config R K V) (w : List (R × V)) :
    runRoleRepairs σ w = runRepairs σ (w.map fun rv => (σ.occ rv.1, rv.2)) := by
  induction w generalizing σ with
  | nil => rfl
  | cons rv w ih => exact ih (repairRole rv.1 rv.2 σ)

theorem roleState_repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) (r' : R) :
    roleState (repairRole r v σ) r' = if σ.occ r' = σ.occ r then v else roleState σ r' := by
  simp only [roleState, repairRole, repair, Function.comp_apply, Function.update_apply]

/-- Equal role state and equal co-occupancy pattern suffice under role-addressed repairs
(no hypothesis on `V`). -/
theorem roleRepairs_sufficient [DecidableEq K] (σ σ' : Config R K V)
    (h0 : roleState σ = roleState σ') (hk : ∀ r r', (σ.occ r = σ.occ r' ↔ σ'.occ r = σ'.occ r'))
    (w : List (R × V)) : roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w) := by
  induction w generalizing σ σ' with
  | nil => exact h0
  | cons rv w ih =>
    apply ih (repairRole rv.1 rv.2 σ) (repairRole rv.1 rv.2 σ')
    · funext r'
      rw [roleState_repairRole, roleState_repairRole]
      by_cases he : σ.occ r' = σ.occ rv.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true ((hk r' rv.1).mp he))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => he ((hk r' rv.1).mpr h))), h0]
    · exact hk

/-- **Nerode state under role-addressed repairs**: with nontrivial conditions, two
configurations agree at role level after every role-addressed repair sequence iff they have the
same role state and the same co-occupancy pattern (which roles share an occupant). -/
theorem roleRepairs_future_equiv_iff [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' ∧ ∀ r r', (σ.occ r = σ.occ r' ↔ σ'.occ r = σ'.occ r') := by
  constructor
  · intro h
    have h0 : roleState σ = roleState σ' := h []
    have one : ∀ (σ σ' : Config R K V), roleState σ = roleState σ' →
        (∀ r v, roleState (repairRole r v σ) = roleState (repairRole r v σ')) →
        ∀ r r', σ.occ r = σ.occ r' → σ'.occ r = σ'.occ r' := by
      intro σ σ' h0 h1 r r' he
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (roleState σ r')
      have := congrFun (h1 r v) r'
      rw [roleState_repairRole, roleState_repairRole, ite_eq_left_of_eq_true _ _ (eq_true he.symm),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hne)), ← h0] at this
      exact hv this
    have h1 : ∀ r v, roleState (repairRole r v σ) = roleState (repairRole r v σ') :=
      fun r v => h [(r, v)]
    exact ⟨h0, fun r r' => ⟨one σ σ' h0 h1 r r',
      one σ' σ h0.symm (fun r v => (h1 r v).symm) r r'⟩⟩
  · rintro ⟨h0, hk⟩ w
    exact roleRepairs_sufficient σ σ' h0 hk w

/-- Whatever the occupancy, then, no sequence of role-addressed repairs tells two configurations with one role apart
unless their role states differ. -/
theorem one_role_roleRepairs_iff [DecidableEq K] [Subsingleton R] (σ σ' : Config R K V) :
    (∀ w : List (R × V), roleState (runRoleRepairs σ w) = roleState (runRoleRepairs σ' w)) ↔
      roleState σ = roleState σ' := by
  refine ⟨fun h => h [], fun h0 w => roleRepairs_sufficient σ σ' h0 (fun r r' => ?_) w⟩
  obtain rfl := Subsingleton.elim r r'
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The pump: repaired and replaced differ in occupancy, yet no role-addressed repair sequence
ever tells them apart. -/
theorem Pump.roleRepairs_never_distinguish :
    Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ ∧
      ∀ w : List (Unit × Bool),
        roleState (runRoleRepairs Examples.Pump.repaired w) = roleState (runRoleRepairs Examples.Pump.replaced w) :=
  ⟨Pump.repaired_replaced_occ_ne,
    (one_role_roleRepairs_iff _ _).2 Examples.Pump.role_state_insufficient.1⟩

namespace Examples.TwoRoles

/-! The two-role configurations `Cfg`, `shared` and `separate` are declared in
`Organization/Occupancy/Replacement/RepairVersusReplacement.lean`. -/

theorem same_roleState : roleState shared = roleState separate := by
  funext r; cases r <;> rfl

/-- **With two roles, a role-addressed repair exposes shared occupancy.** -/
theorem roleRepair_exposes_sharing :
    roleState (repairRole true true shared) false ≠
      roleState (repairRole true true separate) «false» := by
  simp [roleState, repairRole, repair, shared, separate]

end Examples.TwoRoles

/-! ### Role-addressed repair together with installation -/

/-- The alphabet {repairRole, install}. -/
inductive Op (R K V : Type) where
  | role (r : R) (v : V)
  | ins (r : R) (k : K)

/-- The action of an operation. -/
def Op.act [DecidableEq R] [DecidableEq K] : Op R K V → Config R K V → Config R K V
  | .role r v, σ => repairRole r v σ
  | .ins r k, σ => install r k σ

/-- Run a sequence of operations. -/
def runOps [DecidableEq R] [DecidableEq K] (σ : Config R K V) (w : List (Op R K V)) :
    Config R K V :=
  w.foldl (fun s o => o.act s) σ

/-- For constituent-addressed repair and installation, `one_step_separates`. -/
theorem roleInstall_future_equiv_iff [DecidableEq R] [DecidableEq K] [Nontrivial V] (r₀ : R)
    (σ σ' : Config R K V) :
    (∀ w : List (Op R K V), roleState (runOps σ w) = roleState (runOps σ' w)) ↔ σ = σ' := by
  constructor
  · intro h
    have hc : σ.cond = σ'.cond := by
      funext k
      have := congrFun (h [Op.ins r₀ k]) r₀
      simpa [runOps, Op.act, roleState, install] using this
    have ho : σ.occ = σ'.occ := by
      funext r
      by_contra hne
      obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
      have := congrFun (h [Op.role r v, Op.ins r₀ (σ.occ r)]) r₀
      simp only [runOps, List.foldl, Op.act, roleState, repairRole, repair, install,
        Function.comp_apply, Function.update_self] at this
      rw [Function.update_of_ne hne, ← hc] at this
      exact hv this
    cases σ; cases σ'; simp_all
  · rintro rfl w; rfl

/-- Role-addressed repair right after installing `k` in that role is constituent repair of `k`. -/
theorem repairRole_install_self [DecidableEq R] [DecidableEq K] (r : R) (k : K) (v : V)
    (σ : Config R K V) : repairRole r v (install r k σ) = install r k (repair k v σ) := by
  simp only [repairRole, install, Function.update_self]
  rfl

end Cascade.Organization.Occupancy.Replacement

/-! ## Views on a non-product admissible class -/

namespace Cascade.Organization.Views

/-- The two coordinate (singleton-window) views on two Boolean constituents. -/
def coord (i : Fin 2) (g : Fin 2 → Bool) : Bool := g i

/-- Two-window gluing for the coordinate views, in `Realized` form: every pair of locally
attainable attributions that agree on the (empty) overlap, i.e. are both empty or both nonempty,
is the profile of some admissible attribution. -/
def CoordGlue (S : Set (Fin 2 → Bool)) : Prop :=
  ∀ e : ∀ _ : Fin 2, Set Bool, (∀ i, e i ⊆ coord i '' S) →
    ((e 0).Nonempty ↔ (e 1).Nonempty) → ∃ G, Realized S coord e G

/-- **Gluing is the weak-pullback (matching-pair) condition** for the coordinate views
(`glue_two_iff` at an empty overlap, stated for `Realized`). -/
theorem coordGlue_iff (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z 0 = x 0 ∧ z 1 = y 1 := by
  constructor
  · intro h x hx y hy
    have hr := h ![{x 0}, {y 1}]
      (fun i => by
        fin_cases i
        · rintro b rfl; exact ⟨x, hx, rfl⟩
        · rintro b rfl; exact ⟨y, hy, rfl⟩)
      ⟨fun _ => ⟨y 1, rfl⟩, fun _ => ⟨x 0, rfl⟩⟩
    rw [realizable_iff_canon] at hr
    have hm : x 0 ∈ profile coord (Agreement.Rejoining.Reconstruction.R S coord ![{x 0}, {y 1}]) 0 := by
      rw [hr.2]; rfl
    obtain ⟨z, ⟨hzS, hz⟩, hz0⟩ := hm
    exact ⟨z, hzS, hz0, hz 1⟩
  · intro h e he hne
    refine ⟨Agreement.Rejoining.Reconstruction.R S coord e, fun w hw => hw.1, ?_⟩
    funext i
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩; exact hw.2 i
    · intro l hl
      fin_cases i
      · obtain ⟨x, hx, rfl⟩ := he 0 hl
        obtain ⟨m, hm⟩ := hne.mp ⟨_, hl⟩
        obtain ⟨y, hy, rfl⟩ := he 1 hm
        obtain ⟨z, hz, hz0, hz1⟩ := h x hx y hy
        refine ⟨z, ⟨hz, ?_⟩, hz0⟩
        intro j; fin_cases j
        · show z 0 ∈ e 0; rw [hz0]; exact hl
        · show z 1 ∈ e 1; rw [hz1]; exact hm
      · obtain ⟨y, hy, rfl⟩ := he 1 hl
        obtain ⟨m, hm⟩ := hne.mpr ⟨_, hl⟩
        obtain ⟨x, hx, rfl⟩ := he 0 hm
        obtain ⟨z, hz, hz0, hz1⟩ := h x hx y hy
        refine ⟨z, ⟨hz, ?_⟩, hz1⟩
        intro j; fin_cases j
        · show z 0 ∈ e 0; rw [hz0]; exact hm
        · show z 1 ∈ e 1; rw [hz1]; exact hl

/-! ### The non-product class `S = {00, 01, 10}` -/

namespace Examples.NonProduct

/-- Two Boolean constituents, not both `true`. -/
def S : Set (Fin 2 → Bool) := {g | ¬ (g 0 = true ∧ g 1 = true)}

/-- Neither coordinate view isolates `00` in `S`. -/
theorem not_isolates_zero : ¬ Isolates S coord (fun _ => false) := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have := congrFun (hi ![false, true] (by simp [S]) rfl) 1
    simp at this
  · have := congrFun (hi ![true, false] (by simp [S]) rfl) 0
    simp at this

/-- **The two coordinate views do not separate `S`.** -/
theorem not_separates : ¬ Separates S coord := by
  rw [separates_iff_isolating]
  intro h
  exact not_isolates_zero (h _ (by simp [S]))

/-- **No family of proper windows separates `S`** (every proper restriction, at once). -/
theorem proper_windows_not_separate :
    ¬ Separates S (fun (U : {U : Set (Fin 2) // U ≠ Set.univ}) (g : Fin 2 → Bool) =>
      Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U.1 g) := by
  rw [separates_iff_isolating]
  intro h
  obtain ⟨⟨U, hU⟩, hiso⟩ := h (fun _ => false) (by simp [S])
  obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hU (Set.eq_univ_of_forall hc)
  have hS : Function.update (fun _ : Fin 2 => false) p true ∈ S := by
    fin_cases p <;> simp [S]
  have hres : Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U
      (Function.update (fun _ : Fin 2 => false) p true) =
      Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U (fun _ => false) := by
    funext q
    simp only [Form.Glue.Windows.JoinDependency.res]
    rw [Function.update_of_ne]
    rintro rfl; exact hp q.2
  have := congrFun (hiso _ hS hres) p
  simp at this

/-- The local attributions "constituent 0 is `true`" and "constituent 1 is `true`". -/
def e : ∀ _ : Fin 2, Set Bool := fun _ => {true}

/-- Each is attained in `S` (by `10` and by `01`), and they agree on the empty overlap. -/
theorem e_attainable : ∀ i, e i ⊆ coord i '' S := by
  intro i; fin_cases i
  · rintro b rfl; exact ⟨![true, false], by simp [S], rfl⟩
  · rintro b rfl; exact ⟨![false, true], by simp [S], rfl⟩

/-- **They do not glue**: their only joint candidate would be `11 ∉ S`. -/
theorem no_glue : ¬ ∃ G, Realized S coord e G := by
  rw [realizable_iff_canon]
  rintro ⟨-, hp⟩
  have hm : true ∈ profile coord (Agreement.Rejoining.Reconstruction.R S coord e) 0 := by
    rw [hp]; exact Set.mem_singleton _
  obtain ⟨g, ⟨hgS, hge⟩, -⟩ := hm
  exact hgS ⟨hge 0, hge 1⟩

/-- The weak-pullback condition fails at the pair `10`, `01`. -/
theorem not_weak_pullback : ¬ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z 0 = x 0 ∧ z 1 = y 1 := by
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h ![true, false] (by simp [S]) ![false, true] (by simp [S])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact hz ⟨h0, h1⟩

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]; exact not_weak_pullback

end Examples.NonProduct

/-! ### The free product and the coupled law, for comparison -/

end Cascade.Organization.Views
namespace Cascade.Organization.Occupancy.Replacement.Examples.Free

theorem not_separates : ¬ Views.Separates Set.univ Views.coord := by
  rw [Views.separates_iff_isolating]
  rintro h
  obtain ⟨i, hi⟩ := h (fun _ => false) trivial
  fin_cases i
  · have := congrFun (hi ![false, true] trivial rfl) 1
    simp at this
  · have := congrFun (hi ![true, false] trivial rfl) 0
    simp at this

theorem coordGlue : Views.CoordGlue Set.univ := by
  rw [Views.coordGlue_iff]
  intro x _ y _
  exact ⟨![x 0, y 1], trivial, rfl, rfl⟩

end Cascade.Organization.Occupancy.Replacement.Examples.Free
namespace Cascade.Organization.Views

namespace Examples.Coupled

/-- Under the coupled law the two coordinate views separate (window `0` alone isolates). -/
theorem coords_separate : Separates S coord := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨0, fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · exact he
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 1 = g 1
    rw [← hg, ← hg']; exact he

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h (fun _ => true) rfl (fun _ => false) rfl
  simp only [S, Set.mem_ofPred_eq] at hz
  rw [hz, h1] at h0
  exact Bool.false_ne_true h0

end Examples.Coupled

end Cascade.Organization.Views
namespace Cascade.Organization.Occupancy.Replacement.Examples.Pinned

/-- Constituent 0 is fixed `false`: `S = {00, 01}`. -/
def S : Set (Fin 2 → Bool) := {g | g 0 = false}

theorem coords_separate : Views.Separates S Views.coord := by
  rw [Views.separates_iff_isolating]
  intro g hg
  refine ⟨1, fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 0 = g 0
    rw [hg, hg']
  · exact he

theorem coordGlue : Views.CoordGlue S := by
  rw [Views.coordGlue_iff]
  intro x hx y hy
  refine ⟨y, hy, ?_, rfl⟩
  simp only [S, Set.mem_ofPred_eq] at hx hy
  rw [hx, hy]

end Cascade.Organization.Occupancy.Replacement.Examples.Pinned
namespace Cascade.Organization.Views

/-- **Separation and gluing have different boundaries once the admissible class is not a full
product.**  For the two coordinate views:
free product — no separation, gluing;
`{00, 01, 10}` — no separation, no gluing;
coupled law `g 0 = g 1` — separation, no gluing;
`{00, 01}` — separation and gluing. -/
theorem coord_boundaries :
    (¬ Separates Set.univ coord ∧ CoordGlue Set.univ) ∧
      (¬ Separates Examples.NonProduct.S coord ∧ ¬ CoordGlue Examples.NonProduct.S) ∧
      (Separates Examples.Coupled.S coord ∧ ¬ CoordGlue Examples.Coupled.S) ∧
      (Separates Occupancy.Replacement.Examples.Pinned.S coord ∧ CoordGlue Occupancy.Replacement.Examples.Pinned.S) :=
  ⟨⟨Occupancy.Replacement.Examples.Free.not_separates, Occupancy.Replacement.Examples.Free.coordGlue⟩,
    ⟨Examples.NonProduct.not_separates, Examples.NonProduct.not_coordGlue⟩,
    ⟨Examples.Coupled.coords_separate, Examples.Coupled.not_coordGlue⟩,
    ⟨Occupancy.Replacement.Examples.Pinned.coords_separate, Occupancy.Replacement.Examples.Pinned.coordGlue⟩⟩

end Cascade.Organization.Views
