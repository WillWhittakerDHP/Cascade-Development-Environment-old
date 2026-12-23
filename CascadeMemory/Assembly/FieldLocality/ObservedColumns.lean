import CascadeMemory.Assembly.FieldLocality.EvidencePairs
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Local amalgamation as equality of observed columns

Over an outside part, a family has the column of inside parts that occur with it, and amalgamation predicts every
occurring inside part with its interface value.  Amalgamation says that the two columns are equal (`amalg_iff_columns`),
local amalgamation that the tests `i ∩ q⁻¹(a)` cannot tell them apart (`localAmalg_iff_hull`).  Isolation says that the
tests notice when a point is missing from its interface fibre, wherever that fibre has another point and two outside
parts lie over it (`isolates_iff_not_mem_hull`).  Separating the points of a fibre from one another is not enough to
force amalgamation (`separating_tests_do_not_force`).  In relational terms local amalgamation is a join dependency with
a selection on one operand and the projection `q` of the inside part (`localAmalg_iff_join`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.ObservedColumns
open Cascade.Assembly Cascade.Assembly.LocalAmalgamation Cascade.FutureTests.Calculus
open Cascade.Assembly.FieldLocality.EvidencePairs

variable {M X Y I A : Type} {Γ : Set M}

/-- The inside parts that occur with the outside part `y`; the same set as `Sufficiency.PointDetermination.col`. -/
def column (S : PreSurgery Γ X Y I) (y : Y) : Set X := {x | ∃ m ∈ Γ, S.out m = y ∧ S.ins m = x}

/-- The occurring inside parts with the interface value of `y`.  `Sufficiency.PointDetermination.predicted` is this set where
`y` occurs and empty elsewhere. -/
def predicted (S : PreSurgery Γ X Y I) (y : Y) : Set X := {x | (∃ m ∈ Γ, S.ins m = x) ∧ S.ι x = S.κ y}

/-- The inside evidences of `𝓘`, each cut by the answers of `q`. -/
def tests (q : X → A) (𝓘 : Set (X → Prop)) : Set (Set X) := {T | ∃ i ∈ 𝓘, ∃ a, T = {x | i x ∧ q x = a}}

theorem column_subset_predicted (S : PreSurgery Γ X Y I) (y : Y) : column S y ⊆ predicted S y := by
  rintro _ ⟨m, hm, rfl, rfl⟩
  exact ⟨⟨m, hm, rfl⟩, S.compat m hm⟩

theorem amalg_iff_columns (S : PreSurgery Γ X Y I) : Amalg S ↔ ∀ m ∈ Γ, column S (S.out m) = predicted S (S.out m) := by
  constructor
  · refine fun h m' hm' => (column_subset_predicted S _).antisymm ?_
    rintro _ ⟨⟨m, hm, rfl⟩, e⟩
    obtain ⟨n, hn, h₁, h₂⟩ := h m hm m' hm' e
    exact ⟨n, hn, h₂, h₁⟩
  · intro h m hm m' hm' e
    obtain ⟨n, hn, h₂, h₁⟩ := (h m' hm').superset ⟨⟨m, hm, rfl⟩, e⟩
    exact ⟨n, hn, h₁, h₂⟩

theorem localAmalg_iff_subset_hull (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) :
    LocalAmalg S q 𝓘 ↔ ∀ m ∈ Γ, predicted S (S.out m) ⊆ hull (tests q 𝓘) (column S (S.out m)) := by
  constructor
  · rintro h m' hm' _ ⟨⟨m, hm, rfl⟩, e⟩ _ ⟨i, hi, a, rfl⟩ ⟨him, rfl⟩
    obtain ⟨n, hn, ho, hin, hq⟩ := h m hm m' hm' e i hi him
    exact ⟨_, ⟨n, hn, ho, rfl⟩, hin, hq⟩
  · intro h m hm m' hm' e i hi him
    obtain ⟨_, ⟨n, hn, ho, rfl⟩, hin, hq⟩ := h m' hm' ⟨⟨m, hm, rfl⟩, e⟩ _ ⟨i, hi, q (S.ins m), rfl⟩ ⟨him, rfl⟩
    exact ⟨n, hn, ho, hin, hq⟩

theorem localAmalg_iff_hull (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) :
    LocalAmalg S q 𝓘 ↔ ∀ m ∈ Γ,
      hull (tests q 𝓘) (column S (S.out m)) = hull (tests q 𝓘) (predicted S (S.out m)) := by
  rw [localAmalg_iff_subset_hull]
  refine forall₂_congr fun m _ => ⟨fun h => same_hull_eq _ _ _ fun T hT => ⟨?_, ?_⟩, fun h x hx => ?_⟩
  · exact fun ⟨x, hx, hT'⟩ => ⟨x, column_subset_predicted S _ hx, hT'⟩
  · exact fun ⟨x, hx, hT'⟩ => h hx T hT hT'
  · exact h.superset fun T _ hT => ⟨x, hx, hT⟩

theorem isolates_iff_not_mem_hull {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)} :
    Isolates ι κ q 𝓘 ↔ ∀ x, (∃ y y₂, y ≠ y₂ ∧ κ y = ι x ∧ κ y₂ = ι x) → (∃ x', x' ≠ x ∧ ι x' = ι x) →
      x ∉ hull (tests q 𝓘) {x' | ι x' = ι x ∧ x' ≠ x} := by
  refine forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, hi, hix, h⟩ hx
    obtain ⟨x', ⟨e, hne⟩, hi', hq⟩ := hx _ ⟨i, hi, q x, rfl⟩ ⟨hix, rfl⟩
    exact hne (h x' e hq hi')
  · by_contra hno
    refine h ?_
    rintro _ ⟨i, hi, a, rfl⟩ ⟨hix, rfl⟩
    by_contra hn
    exact hno ⟨i, hi, hix, fun x' e hq hi' => by_contra fun hne => hn ⟨x', ⟨e, hne⟩, hi', hq⟩⟩

/-- With a constant question and the evidences `x ≠ 0`, `x ≠ 1`, `x ≠ 2` on three inside points over one interface
value, every point has a test that holds there and fails at any given other point. -/
theorem separating_tests_do_not_force :
    let 𝓘 : Set (Fin 3 → Prop) := Set.range fun k x => x ≠ k
    (∀ x x', x ≠ x' → ∃ T ∈ tests (fun _ => ()) 𝓘, x ∈ T ∧ x' ∉ T) ∧
      ¬ Forces (fun _ => ()) (fun _ : Bool => ()) (fun _ => ()) {p | p.1 ∈ 𝓘} := by
  refine ⟨fun x x' h => ⟨_, ⟨_, ⟨x', rfl⟩, (), rfl⟩, ⟨h, rfl⟩, fun h' => h'.1 rfl⟩, fun h => ?_⟩
  obtain ⟨⟨_, o⟩, ⟨k, rfl⟩, h0, ho, hk⟩ := forces_iff.1 h 0 true rfl ⟨1, by decide, rfl⟩ ⟨false, by decide, rfl⟩
  have key : ∀ k : Fin 3, 0 ≠ k → ∃ x, x ≠ k ∧ x ≠ 0 := by decide
  obtain ⟨x, hx, hx0⟩ := key k h0
  exact hx0 (hk x true rfl hx ho rfl).1

theorem localAmalg_iff_amalg_of_injective_on_occurring (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop))
    (hq : ∀ m ∈ Γ, ∀ n ∈ Γ, S.ι (S.ins m) = S.ι (S.ins n) → q (S.ins m) = q (S.ins n) → S.ins m = S.ins n)
    (h𝓘 : ∀ m ∈ Γ, ∃ i ∈ 𝓘, i (S.ins m)) : LocalAmalg S q 𝓘 ↔ Amalg S :=
  ⟨amalg_of_localAmalg_fibreInj S q 𝓘 hq h𝓘, fun h => localAmalg_of_amalg S h q 𝓘⟩

/-- Only the inside operand is selected by `i`: the member that supplies the outside part need not satisfy it. -/
theorem localAmalg_iff_join (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) :
    LocalAmalg S q 𝓘 ↔ ∀ i ∈ 𝓘, (fun m => (q (S.ins m), S.out m)) '' {m ∈ Γ | i (S.ins m)} =
      assembleThen q id (S.ins '' {m ∈ Γ | i (S.ins m)}) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  constructor
  · refine fun h i hi => Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨(S.ins m, S.out m), ⟨⟨m, hm, rfl⟩, ⟨m, hm.1, rfl⟩, S.compat m hm.1⟩, rfl⟩
    · rintro _ ⟨⟨_, _⟩, ⟨⟨m, ⟨hm, him⟩, rfl⟩, ⟨m', hm', rfl⟩, e⟩, rfl⟩
      obtain ⟨n, hn, ho, hin, hq⟩ := h m hm m' hm' e i hi him
      exact ⟨n, ⟨hn, hin⟩, Prod.ext hq ho⟩
  · intro h m hm m' hm' e i hi him
    obtain ⟨n, ⟨hn, hin⟩, h'⟩ := (h i hi).superset
      ⟨(S.ins m, S.out m'), ⟨⟨m, ⟨hm, him⟩, rfl⟩, ⟨m', hm', rfl⟩, e⟩, rfl⟩
    exact ⟨n, hn, (Prod.mk.inj h').2, hin, (Prod.mk.inj h').1⟩

end Cascade.Assembly.FieldLocality.ObservedColumns
