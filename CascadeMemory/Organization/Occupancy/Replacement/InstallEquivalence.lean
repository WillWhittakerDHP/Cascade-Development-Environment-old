import CascadeMemory.Organization.Occupancy.Replacement.InstallBoundaries
import CascadeMemory.Inquiry.ChangeVersusRevision.Boundaries
import CascadeMemory.Inquiry.ChangeVersusRevision.Separations

/-!
# Hypotheses of the results on repairs, installations and separating views

* With a role, future equivalence under installations is equality of conditions and of role state
  (`installs_future_equiv_iff`), and equality of configurations when the conditions are injective
  (`install_future_equiv_eq_of_injective`).  Without a role it is total (`install_no_role_trivial`).
* That future equivalence under repairs and installations is equality (`repairInstall_future_equiv_iff`) is proved
  for at least two conditions, and this cannot be dropped: with one condition and two constituents, different
  occupancies are never told apart (`repairInstall_needs_nontrivial`).
* `bool_separates_card` needs a class of at least three elements (`bool_two_points_one_view`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

theorem roleState_install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) (r' : R) :
    roleState (install r k σ) r' = if r' = r then σ.cond k else roleState σ r' := by
  simp only [roleState, install, Function.comp_apply, Function.update_apply]
  split_ifs <;> rfl

theorem install_no_role_trivial (σ σ' : Config Empty K V) (w : List (Empty × K)) :
    roleState (runInstalls σ w) = roleState (runInstalls σ' w) := funext (fun r => r.elim)

theorem install_future_equiv_eq_of_injective [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (hinj : Function.Injective σ.cond)
    (h : ∀ w : List (R × K), roleState (runInstalls σ w) = roleState (runInstalls σ' w)) :
    σ = σ' := by
  haveI : Nonempty R := ⟨r₀⟩
  obtain ⟨hc, h0⟩ := (installs_future_equiv_iff σ σ').mp h
  have ho : σ.occ = σ'.occ := by
    funext r
    apply hinj
    have := congrFun h0 r
    simp only [roleState, Function.comp_apply] at this
    rw [this, hc]
  cases σ; cases σ'; simp_all

theorem repairInstall_needs_nontrivial :
    Examples.InstallOnly.a.occ ≠ Examples.InstallOnly.b.occ ∧
      ∀ (σ σ' : Config Unit (Fin 2) Unit) (w : List (RIOp Unit (Fin 2) Unit)),
        roleState (runRI σ w) = roleState (runRI σ' w) := by
  refine ⟨fun h => ?_, fun _ _ _ => funext fun _ => rfl⟩
  have := congrFun h ()
  simp [Examples.InstallOnly.a, Examples.InstallOnly.b] at this

end Cascade.Organization.Occupancy.Replacement

namespace Cascade.Organization.Views

theorem bool_two_points_one_view :
    Separates (Set.univ : Set Bool) (L := fun _ => Bool) (fun (_ : Unit) (b : Bool) => b) ∧
      (Set.univ : Set Bool).ncard = 2 ∧ Nat.card Unit = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [separates_iff_isolating]
  intro w _
  exact ⟨(), fun w' _ h => h⟩

end Cascade.Organization.Views
