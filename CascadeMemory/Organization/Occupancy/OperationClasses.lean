import CascadeMemory.Organization.Occupancy.Replacement
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

open Cascade.Organization.Occupancy.Replacement (Config install repair repairRole roleState)

/-!
# Composition of future equivalences across operation classes

For an alphabet `A` acting by `act : A → Config → Config`, `Fut act σ σ'` is agreement of
`roleState` after every word (left to right): the future equivalence `EntryLedger.Fut` for the observation
`roleState` and all letters, so an invariant relation gives it by `EntryLedger.le_fut`.  The union of two alphabets is
`Sum.elim f g`.

* The joint relation is always contained in each pure one (`fut_union_le`).
* For constituent repairs and installations it is their intersection, with no hypotheses
  (`fut_rep_ins_iff`): without a role or without two conditions every relation is total.
* Role-addressed repairs add nothing to constituent repairs, again with no hypotheses (`fut_rep_rr_iff`).
* Role-addressed repairs and installations do not compose: with one role, two pumps and both conditions
  `false`, configurations with different occupants are equivalent under each class and not under both
  (`Examples.RoleWitness.strict`).
* With a role and two conditions, future equivalence under constituent repairs and installations is equality of
  configurations (`fut_union_le`, `occ_eq_of_fut_rep`, `cond_eq_of_fut_ins`), and so it is under role repairs and
  installations (`Replacement.roleInstall_future_equiv_iff`).  `Replacement.Evicting.fut_eq_iff` states this for
  evicting occupancy.
* Acting on one component only is not sufficient for composition (`Examples.SwapWitness.strict`): the alphabets
  {repair 1 false}, which reads nothing and writes conditions, and {swap the occupant}, which reads and writes
  occupancy, have a joint future equivalence strictly finer than the intersection.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.OperationClasses

open Replacement
open Withdrawal.Ledgers

variable {R K V : Type}

/-- Future equivalence under an alphabet, observed at role level. -/
def Fut {A : Type} (act : A → Config R K V → Config R K V) (σ σ' : Config R K V) : Prop :=
  EntryLedger.Fut (fun σ a => act a σ) roleState Set.univ σ σ'

theorem fut_union_le {A B : Type} (f : A → Config R K V → Config R K V)
    (g : B → Config R K V → Config R K V) (σ σ' : Config R K V)
    (h : Fut (Sum.elim f g) σ σ') : Fut f σ σ' ∧ Fut g σ σ' := by
  refine ⟨fun w _ => ?_, fun w _ => ?_⟩
  · simpa only [EntryLedger.runOps, List.foldl_map, Sum.elim_inl] using h (w.map Sum.inl) (by simp)
  · simpa only [EntryLedger.runOps, List.foldl_map, Sum.elim_inr] using h (w.map Sum.inr) (by simp)

theorem fut_trivial {A : Type} (act : A → Config R K V → Config R K V)
    (h : IsEmpty R ∨ Subsingleton V) (σ σ' : Config R K V) : Fut act σ σ' := by
  intro w _; funext r
  rcases h with h | h
  · exact (IsEmpty.false r).elim
  · exact Subsingleton.elim _ _

def repAct [DecidableEq K] : K × V → Config R K V → Config R K V :=
  fun kv σ => repair kv.1 kv.2 σ
def insAct [DecidableEq R] : R × K → Config R K V → Config R K V :=
  fun rk σ => install rk.1 rk.2 σ
def rrAct [DecidableEq K] : R × V → Config R K V → Config R K V :=
  fun rv σ => repairRole rv.1 rv.2 σ

theorem occ_eq_of_fut_rep [DecidableEq K] [Nontrivial V] (σ σ' : Config R K V)
    (h : Fut (repAct (R := R)) σ σ') : σ.occ = σ'.occ := by
  funext r
  by_contra hne
  obtain ⟨v, hv⟩ := exists_ne (σ.cond (σ.occ r))
  have h0 : σ.cond (σ.occ r) = σ'.cond (σ'.occ r) := congrFun (h [] (by simp)) r
  have h1 := congrFun (h [(σ.occ r, v)] (by simp)) r
  have e1 : roleState (EntryLedger.runOps (fun σ a => repAct a σ) σ [(σ.occ r, v)]) r = v := by
    simp [EntryLedger.runOps, repAct, roleState, repair]
  have e2 : roleState (EntryLedger.runOps (fun σ a => repAct a σ) σ' [(σ.occ r, v)]) r = σ'.cond (σ'.occ r) := by
    simp only [EntryLedger.runOps, List.foldl, repAct, roleState, repair, Function.comp_apply]
    exact Function.update_of_ne (Ne.symm hne) _ _
  rw [e1, e2] at h1
  exact hv (h0.trans h1.symm).symm

theorem cond_eq_of_fut_ins [DecidableEq R] (r₀ : R) (σ σ' : Config R K V)
    (h : Fut (insAct (V := V)) σ σ') : σ.cond = σ'.cond := by
  funext k
  have := congrFun (h [(r₀, k)] (by simp)) r₀
  simpa [EntryLedger.runOps, insAct, roleState, install] using this

theorem fut_rep_ins_iff [DecidableEq R] [DecidableEq K] (σ σ' : Config R K V) :
    Fut (Sum.elim (repAct (R := R)) (insAct (V := V))) σ σ' ↔
      Fut (repAct (R := R)) σ σ' ∧ Fut (insAct (V := V)) σ σ' := by
  refine ⟨fut_union_le _ _ σ σ', fun ⟨hr, hi⟩ => ?_⟩
  by_cases hR : IsEmpty R
  · exact fut_trivial _ (Or.inl hR) σ σ'
  by_cases hV : Subsingleton V
  · exact fut_trivial _ (Or.inr hV) σ σ'
  obtain ⟨r₀⟩ := not_isEmpty_iff.mp hR
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  have : σ = σ' := Config.ext' (occ_eq_of_fut_rep σ σ' hr) (cond_eq_of_fut_ins r₀ σ σ' hi)
  subst this
  exact fun _ _ => rfl

theorem fut_rep_rr_iff [DecidableEq K] (σ σ' : Config R K V) :
    Fut (Sum.elim (repAct (R := R)) (rrAct (R := R))) σ σ' ↔ Fut (repAct (R := R)) σ σ' := by
  refine ⟨fun h => (fut_union_le _ _ σ σ' h).1, fun h => ?_⟩
  by_cases hV : Subsingleton V
  · exact fut_trivial _ (Or.inr hV) σ σ'
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  refine EntryLedger.le_fut (Fut (repAct (R := R))) (fun _ _ h => h [] (by simp)) ?_ h
  intro τ τ' a _ hτ
  have step : ∀ k v, Fut (repAct (R := R)) (repair k v τ) (repair k v τ') :=
    fun k v w _ => hτ ((k, v) :: w) (by simp)
  cases a with
  | inl kv => exact step kv.1 kv.2
  | inr rv =>
    have ho := occ_eq_of_fut_rep τ τ' hτ
    show Fut repAct (repair (τ.occ rv.1) rv.2 τ) (repair (τ'.occ rv.1) rv.2 τ')
    rw [← ho]
    exact step _ _

/-! ## Role-addressed repair and installation do not compose -/

namespace Examples.RoleWitness

/-! The pair is `InstallOnly.a`, `InstallOnly.b` of
`Organization/Occupancy/Replacement/InstallBoundaries.lean`: one role, pump 0 or pump 1 installed,
both pumps failed. -/
open Examples.InstallOnly (a b)

theorem fut_rr : Fut (rrAct (K := Fin 2)) a b := by
  refine EntryLedger.le_fut (fun σ σ' => roleState σ = roleState σ') (fun _ _ h => h) ?_ (funext fun _ => rfl)
  rintro σ σ' ⟨r, v⟩ _ _
  funext u
  simp [rrAct, repairRole, repair, roleState]

theorem fut_ins : Fut (insAct (V := Bool)) a b :=
  EntryLedger.le_fut (fun σ σ' => σ.cond = σ'.cond ∧ roleState σ = roleState σ')
    (fun _ _ h => h.2) (fun σ σ' rk _ h => install_preserves σ σ' h.1 h.2 rk.1 rk.2)
    ⟨rfl, funext fun _ => rfl⟩

theorem not_fut_joint : ¬ Fut (Sum.elim (rrAct (K := Fin 2)) (insAct (V := Bool))) a b := by
  intro h
  have := congrFun (h [Sum.inl ((), true), Sum.inr ((), 0)] (by simp)) ()
  revert this
  decide

theorem strict : (Fut (rrAct (K := Fin 2)) a b ∧ Fut (insAct (V := Bool)) a b) ∧
    ¬ Fut (Sum.elim (rrAct (K := Fin 2)) (insAct (V := Bool))) a b :=
  ⟨⟨fut_rr, fut_ins⟩, not_fut_joint⟩

end Examples.RoleWitness

/-! ## Letters that act on one component -/

namespace Examples.SwapWitness

/-- Swap the occupant of the single role: reads and writes occupancy only. -/
def swap (σ : Examples.Pump.Cfg) : Examples.Pump.Cfg := ⟨fun r => if σ.occ r = 0 then 1 else 0, σ.cond⟩

/-- Repair constituent 1 to `false`: reads nothing, writes conditions only. -/
def rep1 (σ : Examples.Pump.Cfg) : Examples.Pump.Cfg := repair 1 false σ

def swapAct : Unit → Examples.Pump.Cfg → Examples.Pump.Cfg := fun _ => swap
def rep1Act : Unit → Examples.Pump.Cfg → Examples.Pump.Cfg := fun _ => rep1

theorem swap_swap (σ : Examples.Pump.Cfg) : swap (swap σ) = σ := by
  refine Config.ext' (funext fun r => ?_) rfl
  simp only [swap]
  have key : ∀ k : Fin 2, (if (if k = 0 then (1 : Fin 2) else 0) = 0 then (1 : Fin 2) else 0) = k := by
    decide
  exact key _

theorem rep1_rep1 (σ : Examples.Pump.Cfg) : rep1 (rep1 σ) = rep1 σ := by
  refine Config.ext' rfl ?_
  simp [rep1, repair]

/-- Occupant 1, conditions (true, false), against `Pump.start` with occupant 0, conditions (false, true). -/
def b : Examples.Pump.Cfg := ⟨fun _ => 1, ![true, false]⟩

theorem fut_rep1 : Fut rep1Act Examples.Pump.start b := by
  refine EntryLedger.le_fut
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (rep1 σ) = roleState (rep1 σ'))
    (fun _ _ h => h.1) ?_ ⟨?_, ?_⟩
  · rintro σ σ' _ _ ⟨_, h2⟩
    exact ⟨h2, by simp only [rep1Act, rep1_rep1]; exact h2⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem fut_swap : Fut swapAct Examples.Pump.start b := by
  refine EntryLedger.le_fut
    (fun σ σ' => roleState σ = roleState σ' ∧ roleState (swap σ) = roleState (swap σ'))
    (fun _ _ h => h.1) ?_ ⟨?_, ?_⟩
  · rintro σ σ' _ _ ⟨h1, h2⟩
    exact ⟨h2, by simp only [swapAct, swap_swap]; exact h1⟩
  · funext u; rfl
  · funext u; cases u; decide

theorem not_fut_joint : ¬ Fut (Sum.elim rep1Act swapAct) Examples.Pump.start b := by
  intro h
  have := congrFun (h [Sum.inr (), Sum.inl ()] (by simp)) ()
  revert this
  decide

theorem strict : (Fut rep1Act Examples.Pump.start b ∧ Fut swapAct Examples.Pump.start b) ∧
    ¬ Fut (Sum.elim rep1Act swapAct) Examples.Pump.start b :=
  ⟨⟨fut_rep1, fut_swap⟩, not_fut_joint⟩

end Examples.SwapWitness

end Cascade.Organization.Occupancy.OperationClasses
