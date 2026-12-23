import Organization.Perspectives

/-!
# Realization and supply are two axes, and the classification chooses neither reading of a supply

Whether a signature is realized is a fact about the bearers; whether it is allowed, excluded or not yet supplied is
a fact about the supply.  Every combination except realized and excluded occurs under one consistent supply.  The
firm and the open organization are the closed-world reading of a supply and its open-world reading restricted to one
class per perspective: they can agree on every class readout and differ on what is possible.
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.SupplyReadings
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

/-- The status of a signature is a pair: realized or not (a fact about the bearers) with allowed, excluded or no
entry (a fact about the supply).  Having no entry is not a degree of possibility.  Realized with excluded is an
inconsistency between bearers and supply, the failure of `Supply.Consistent`, and not a further status; the other
five pairs occur together, here for single-valued signatures of one perspective. -/
theorem five_statuses : ∃ (S : Supply Unit fun _ => ℕ) (cls : Unit → Bool → ℕ → Prop), S.Consistent cls ∧
    let s : ℕ → Unit → Set ℕ := fun n _ => {n}
    let realized := fun n => ∃ b, sig cls b = s n
    (realized 0 ∧ s 0 ∈ S.allowed) ∧ (¬ realized 1 ∧ s 1 ∈ S.allowed) ∧ (¬ realized 2 ∧ s 2 ∈ S.excluded) ∧
      (realized 3 ∧ s 3 ∉ S.allowed ∪ S.excluded) ∧ (¬ realized 4 ∧ s 4 ∉ S.allowed ∪ S.excluded) := by
  have inj {m n : ℕ} : ((fun _ => {m} : Unit → Set ℕ) = fun _ => {n}) ↔ m = n :=
    ⟨fun h => Set.singleton_injective (congrFun h ()), fun h => h ▸ rfl⟩
  have hsig (b : Bool) : sig (fun (_ : Unit) b c => c = cond b 0 3) b = fun _ => {cond b 0 3} := rfl
  refine ⟨⟨{fun _ => {0}, fun _ => {1}}, {fun _ => {2}}, ?_⟩, fun _ b c => c = cond b 0 3, ?_, ?_⟩
  · simp [inj]
  · intro b; rw [hsig]; cases b <;> simp [inj]
  · simp only [hsig, Bool.exists_bool, inj, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-- **Whether the allowed list is exhaustive is a separate supply.**  Under `ThreeStatus.S` both readings give every
class readout of the classification itself, and yet A2 and F2 may be had together in the open organization and not in
the firm one: nothing in the classification decides between the readings. -/
theorem classification_leaves_reading_open :
    let cls := AllowedUnrealized.cls
    let S := ThreeStatus.S
    (∀ p c d, (SetMeans (AllowOrg S.allowed) (allowModel cls S.allowed) (.cls p c) (.atom d) ↔ cls p d c) ∧
      (SetMeans (AllowOrg S.openAllow) (allowModel cls S.openAllow) (.cls p c) (.atom d) ↔ cls p d c)) ∧
    (∃ s ∈ S.openAllow, true ∈ s false ∧ true ∈ s true) ∧ ¬ ∃ s ∈ S.allowed, true ∈ s false ∧ true ∈ s true := by
  intro cls S
  have hs : ∀ b, sig cls b = ThreeStatus.sv false false := fun b => by
    funext p; cases p <;> rfl
  refine ⟨fun p c d => ⟨allow_const_iff cls _ (fun b => hs b) p c d, allow_const_iff cls _ (fun b => ?_) p c d⟩, ?_⟩
  · rw [hs]
    exact ⟨ThreeStatus.sv_single _ _, fun h => absurd (ThreeStatus.sv_inj h).2 (by decide)⟩
  · simpa only [allow_below_both_iff] using ThreeStatus.open_cell_firm_none

end Cascade.Organization.Perspectives.SupplyReadings
