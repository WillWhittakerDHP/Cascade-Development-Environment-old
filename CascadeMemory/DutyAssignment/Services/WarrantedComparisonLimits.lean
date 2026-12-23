import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Function
import Cascade.Answer.Field
import Cascade.Observation
import CascadeMemory.DutyAssignment.Services.WarrantedComparison
import CascadeMemory.DutyAssignment.Services.Location

open Cascade.DutyAssignment.Services.WarrantedComparison (PathState PathState.filter PathState.inlet allFilter allValve
  endpoints reversedOutlet sameOutlet crossed)

/-!
# Limits of the comparison of attributions

A correspondence chosen after the fact to make answers agree tests only the partitions, location to a set of components
lies between a violation and a located fault, and the midpoint reading settles only the valve's share, and only when
it is taken on the same occasion.  The path states and outlet sets are those of
`DutyAssignment/Services/WarrantedComparison.lean`.
-/

namespace Cascade.DutyAssignment.Services.WarrantedComparison.Limits

open Cascade Cascade.Answer Cascade.Observation

/-! ## Correspondences chosen after the fact -/

section Correspondence
variable {M A B : Type}

/-! Some relabelling `σ` with `p = σ ∘ q` on the family exists iff `q` resolves `p`
(`Cascade.Observation.resolves_iff_factor`), not only when the partitions agree.  So agreement under a correspondence
chosen afterwards tests refinement of partitions and nothing finer: a pointwise discrepancy, or a false one, is relative
to a correspondence warranted on other grounds. -/

/-- A correspondence can exist while the partitions differ: `σ` need not be injective. -/
theorem correspondence_without_restates :
    (∃ σ : Bool → Unit, ∀ m ∈ (Set.univ : Set Bool), (fun _ => ()) m = σ (id m)) ∧
    ¬ Restates (Set.univ : Set Bool) (fun _ : Bool => ()) (id : Bool → Bool) := by
  refine ⟨⟨fun _ => (), fun _ _ => rfl⟩, ?_⟩
  intro h
  have := h.1 true trivial false trivial rfl
  exact Bool.noConfusion this

/-- Exact content of "same partition ⇒ relabelling": `Restates` iff some σ, injective on the
realized labels `q '' Γ`, carries `q` to `p` on Γ. -/
theorem restates_iff_injective_correspondence [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B) :
    Restates Γ p q ↔ ∃ σ : B → A, Set.InjOn σ (q '' Γ) ∧ ∀ m ∈ Γ, p m = σ (q m) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := resolves_iff_factor.mp h.2
    refine ⟨σ, ?_, hσ⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact h.1 m hm m' hm' (by rw [hσ m hm, hσ m' hm', he])
  · rintro ⟨σ, hinj, hσ⟩
    refine ⟨fun m hm m' hm' he => hinj ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ ?_,
      fun m hm m' hm' he => by rw [hσ m hm, hσ m' hm', he]⟩
    rw [← hσ m hm, ← hσ m' hm', he]

end Correspondence

/-! ## The crossed evidence *is* the reversed permission set -/

theorem crossed_eq_reversed : crossed = reversedOutlet := by
  ext ⟨a, b⟩; cases a <;> cases b <;> simp [crossed, reversedOutlet]

theorem crossed_eq_compl_same : crossed = sameOutletᶜ := by
  ext ⟨a, b⟩; simp [crossed, sameOutlet]

/-! ## Location to a set of components -/

section Location
variable {ι : Type} {X : ι → Type}

/-- Requirement restricted to the components in `K`. -/
def ReqOn (P : ∀ i, Set (X i)) (K : Set ι) : Set (∀ i, X i) := {v | ∀ i ∈ K, v i ∈ P i}

/-! Located to the set `K` (every surviving case breaks some component of `K`) is
`Cascade.DutyAssignment.Services.Division.CoordLocatedTo`. -/

/-- Location to `K` is exactly violation of the requirement restricted to `K`. -/
theorem locatedTo_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) :
    Services.Division.CoordLocatedTo J P K ↔ J ∩ ReqOn P K = ∅ := by
  constructor
  · intro h; ext v
    simp only [Set.mem_inter_iff, ReqOn, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hv hall
    obtain ⟨i, hi, hn⟩ := h v hv
    exact hn (hall i hi)
  · intro h v hv
    by_contra hc
    have : v ∈ J ∩ ReqOn P K :=
      ⟨hv, fun i hi => Classical.byContradiction fun hn => hc ⟨i, hi, hn⟩⟩
    rw [h] at this; exact this

/-- Violation = location to all components; ∃∀ location = location to a singleton. -/
theorem locatedTo_univ_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) :
    Services.Division.CoordLocatedTo J P Set.univ ↔ ∀ v ∈ J, ∃ i, v i ∉ P i := by
  simp [Services.Division.CoordLocatedTo]

theorem locatedTo_singleton_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (i : ι) :
    Services.Division.CoordLocatedTo J P {i} ↔ ∀ v ∈ J, v i ∉ P i := by
  simp [Services.Division.CoordLocatedTo]

/-- Locating sets are upward closed. -/
theorem locatedTo_mono {J : Set (∀ i, X i)} {P : ∀ i, Set (X i)} {K K' : Set ι}
    (h : Services.Division.CoordLocatedTo J P K) (hk : K ⊆ K') : Services.Division.CoordLocatedTo J P K' := fun v hv =>
  let ⟨i, hi, hn⟩ := h v hv; ⟨i, hk hi, hn⟩

end Location

/-- Three valves, report "valve 0 or valve 1 open": located to {0,1}, to no singleton,
and valve 2 is cleared.  This lies between a mere violation (∀∃) and a fault located at one component (∃∀). -/
def report01 : Set (Fin 3 → Bool) := {v | (v 0 = true ∨ v 1 = true) ∧ v 2 = false}

theorem report01_located_pair :
    Services.Division.CoordLocatedTo (X := fun _ => Bool) report01 (fun _ => {false}) {0, 1} := by
  rintro v ⟨h | h, _⟩
  · exact ⟨0, by simp, by simp [h]⟩
  · exact ⟨1, by simp, by simp [h]⟩

theorem report01_no_singleton (i : Fin 3) :
    ¬ Services.Division.CoordLocatedTo (X := fun _ => Bool) report01 (fun _ => {false}) {i} := by
  rw [locatedTo_singleton_iff]
  intro h
  by_cases hi : i = 0
  · subst hi
    exact h (fun j => decide (j = 1)) (by simp [report01]) (by simp)
  · exact h (fun j => decide (j = 0)) (by simp [report01]) (by simp [hi])

/-! ## The midpoint fixes the valve share but not the filter share; and occasion -/

def withMid (m : ℚ) : Set PathState := {x | x ∈ endpoints ∧ x.s - x.line - x.filter = m}

def a20 : PathState := ⟨60, 0, 40, 12, le_refl _, by norm_num, by norm_num⟩
def b20 : PathState := ⟨60, 40, 0, 12, by norm_num, le_refl _, by norm_num⟩

/-- After the intermediate reading (here 20) the filter's share is still open: the line can
take it. The apportionment is fixed only as valve vs. (line + filter). -/
theorem filter_share_open_after_mid : Field.Underdetermined (withMid 20) PathState.filter :=
  ⟨a20, ⟨⟨rfl, by norm_num [PathState.inlet, a20]⟩, by norm_num [a20]⟩,
   b20, ⟨⟨rfl, by norm_num [PathState.inlet, b20]⟩, by norm_num [b20]⟩, by norm_num [a20, b20]⟩

/-- The shortfall verdict does not use the supply reading at all. -/
theorem shortfall_without_supply :
    ∀ x : PathState, x.inlet = 8 → x.inlet ∉ Set.Icc (40 : ℚ) 60 := by
  intro x h; rw [h]; norm_num

/-- Two occasions: the endpoints are read on `x`, the intermediate reading on `y`.
Without an occasion-linking premise the valve share on `x` stays open. -/
def twoOcc (m : ℚ) : Set (PathState × PathState) :=
  {p | p.1 ∈ endpoints ∧ p.2.s - p.2.line - p.2.filter = m}

def y20 : PathState := ⟨60, 0, 40, 0, le_refl _, by norm_num, le_refl _⟩

theorem valve_open_across_occasions :
    Field.Underdetermined (twoOcc 20) (fun p => p.1.valve) :=
  ⟨(allFilter, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allFilter]⟩, by norm_num [y20]⟩,
   (allValve, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [y20]⟩,
   by norm_num [allFilter, allValve]⟩

end Cascade.DutyAssignment.Services.WarrantedComparison.Limits
