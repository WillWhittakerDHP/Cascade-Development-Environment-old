import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.Inquiry.Exclusion.Reopening

/-!
# What can be diagnosed about an exclusion

Setting of `Exclusion.Reopening`: an inquiry admits `H ⊆ G`, with record `T` and target `q`.

* Tests cannot tell `H` from `G` iff `G` lies in the hull of `H` for those tests (`same_iff_subset_hull`); for all
  tests built from `T` this says that `H` and `G` have the same records (`same_preimages_iff`).
* Some admitted record confirms the exclusion unless every admitted record also comes from an excluded history
  (`never_confirmed_iff`).  Equal record images do not imply that (`equal_images_confirm`); they imply only that some
  admitted record leaves the exclusion unconfirmed (`exists_unconfirmed`).
* Dependence of a determined answer on the exclusion is seen from `H ∪ K` iff `K` keeps one history with the
  same record and another value (`not_determinedAt_union_iff`).  Failure of the exclusion is shown, without any of
  `G \ H`, by a record outside `T '' H`, and by no record when the images agree (`never_refuted`).
* An encoding can itself exclude histories (`coupled_field`) or hide that a law has a precondition
  (`precondition_hidden_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Exclusion

open FutureTests.Calculus (Same hull hull_greatest)

variable {Ω τ α : Type*} (T : Ω → τ) (q : Ω → α) {H G K : Set Ω}

theorem same_iff_subset_hull (S : Set (Set Ω)) (h : H ⊆ G) : Same S H G ↔ G ⊆ hull S H :=
  ⟨hull_greatest S H G, fun hG U hU =>
    ⟨fun ⟨x, hx, hxU⟩ => ⟨x, h hx, hxU⟩, fun ⟨_, hx, hxU⟩ => hG hx U hU hxU⟩⟩

theorem same_preimages_iff : Same (Set.range (T ⁻¹' ·)) H G ↔ T '' H = T '' G := by
  refine ⟨fun h => Set.ext fun t => h _ ⟨{t}, rfl⟩, ?_⟩
  rintro h _ ⟨V, rfl⟩
  have key (F : Set Ω) : FutureTests.Calculus.Hit F (T ⁻¹' V) ↔ ∃ t ∈ T '' F, t ∈ V := by
    simp [FutureTests.Calculus.Hit]
  rw [key, key, h]

/-- The record `t` confirms the exclusion: every history of `G` with this record is admitted. -/
def Confirmed (H G : Set Ω) (t : τ) : Prop := ∀ g ∈ G, T g = t → g ∈ H

theorem never_confirmed_iff : (∀ t ∈ T '' H, ¬ Confirmed T H G t) ↔ T '' H ⊆ T '' (G \ H) := by
  simp only [Confirmed, not_forall, Set.subset_def, Set.mem_image, Set.mem_diff]
  exact forall₂_congr fun t _ => ⟨fun ⟨g, hg, e, hn⟩ => ⟨g, ⟨hg, hn⟩, e⟩, fun ⟨g, ⟨hg, hn⟩, e⟩ => ⟨g, hg, e, hn⟩⟩

theorem exists_unconfirmed (himg : T '' H = T '' G) (h : ¬ G ⊆ H) : ∃ t ∈ T '' H, ¬ Confirmed T H G t :=
  let ⟨g, hg, hn⟩ := Set.not_subset.1 h
  ⟨T g, himg ▸ ⟨g, hg, rfl⟩, fun hc => hn (hc g hg rfl)⟩

/-- History `2` is excluded and shares its record with `1`; the record of `0` confirms the exclusion. -/
theorem equal_images_confirm :
    let T : Fin 3 → Bool := ![false, true, true]
    T '' {0, 1} = T '' Set.univ ∧ Confirmed T {0, 1} Set.univ false := by
  refine ⟨Set.ext fun b => ?_, fun g _ => ?_⟩
  · cases b <;> simp
  · fin_cases g <;> simp

/-- Controls are one-sided.  A history is a set `D` of admitted differences with the set of differences the controls
exposed, all in `D`; the exclusion says that `D` lies within a bound `B`, such as `{0}` or an interval.  No exposed
differences, finitely many or not, confirm the bound, and they refute it iff one of them lies outside `B`.  Nothing
here supplies that the controls exhaust `D`. -/
theorem controls_one_sided {δ : Type*} {B : Set δ} (hB : B ≠ Set.univ) (R : Set δ) :
    let G : Set (Set δ × Set δ) := {ω | ω.2 ⊆ ω.1}
    let H := {ω ∈ G | ω.1 ⊆ B}
    ¬ Confirmed Prod.snd H G R ∧ (R ∉ Prod.snd '' H ↔ ∃ d ∈ R, d ∉ B) := by
  refine ⟨fun h => hB (Set.univ_subset_iff.1 (h (Set.univ, R) (Set.subset_univ R) rfl).2), ?_⟩
  rw [← Set.not_subset, not_iff_not]
  exact ⟨fun ⟨_, ⟨h, hD⟩, e⟩ => e ▸ h.trans hD, fun h => ⟨(R, R), ⟨Set.Subset.refl R, h⟩, rfl⟩⟩

variable {T q}

theorem not_determinedAt_union_iff {η : Ω} (hη : η ∈ H) (hH : DeterminedAt T q H (T η)) :
    ¬ DeterminedAt T q (H ∪ K) (T η) ↔ ∃ g ∈ K, T g = T η ∧ q g ≠ q η := by
  rw [survives_iff T q Set.subset_union_left _ η hη rfl]
  push Not
  exact ⟨fun ⟨g, hg, e, hn⟩ => ⟨g, hg.resolve_left fun h => hn (hH g h η hη e rfl), e, hn⟩,
    fun ⟨g, hg, h⟩ => ⟨g, .inr hg, h⟩⟩

/-- What has to be kept of `G` for `H ∪ K` to give the verdicts of `G` at every admitted record: one disagreeing
history for each record at which `G` has one. -/
theorem retained_verdicts_iff (hHG : H ⊆ G) :
    (∀ η ∈ H, DeterminedAt T q H (T η) → (DeterminedAt T q (H ∪ K) (T η) ↔ DeterminedAt T q G (T η))) ↔
      ∀ η ∈ H, DeterminedAt T q H (T η) →
        ((∃ g ∈ K, T g = T η ∧ q g ≠ q η) ↔ ∃ g ∈ G, T g = T η ∧ q g ≠ q η) := by
  refine forall₃_congr fun η hη hH => ?_
  rw [← not_determinedAt_union_iff hη hH, ← not_determinedAt_union_iff hη hH, Set.union_eq_self_of_subset_left hHG,
    not_iff_not]

/-- The verdicts depend only on the pairs of record and value that occur, so keeping these pairs of `G` keeps them. -/
theorem determinedAt_congr {F F' : Set Ω} (h : (fun ω => (T ω, q ω)) '' F = (fun ω => (T ω, q ω)) '' F') (t : τ) :
    DeterminedAt T q F t ↔ DeterminedAt T q F' t := by
  have key (F : Set Ω) : DeterminedAt T q F t ↔
      ∀ a b, (t, a) ∈ (fun ω => (T ω, q ω)) '' F → (t, b) ∈ (fun ω => (T ω, q ω)) '' F → a = b := by
    simp only [DeterminedAt, Set.mem_image, Prod.mk.injEq]
    exact ⟨fun h a b ⟨ω, hω, e, ea⟩ ⟨ω', hω', e', eb⟩ => ea ▸ eb ▸ h ω hω ω' hω' e e',
      fun h ω hω ω' hω' e e' => h _ _ ⟨ω, hω, e, rfl⟩ ⟨ω', hω', e', rfl⟩⟩
  rw [key, key, h]

/-- Two facts entered in one field: one determines the other in every situation the encoding can represent, and in
none of the records once the facts can vary separately, though the records are the same. -/
theorem coupled_field :
    let H := Set.range fun c : Bool => (c, c)
    Prod.fst '' H = Prod.fst '' (Set.univ : Set (Bool × Bool)) ∧
      ∀ t, DeterminedAt Prod.fst Prod.snd H t ∧ ¬ DeterminedAt Prod.fst Prod.snd (Set.univ : Set (Bool × Bool)) t := by
  refine ⟨by ext; simp, fun t => ⟨?_, fun h => ?_⟩⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ e e'
    exact e.trans e'.symm
  · exact absurd (h (t, false) trivial (t, true) trivial rfl rfl) (by simp)

/-- A law `L` and its version with precondition `P` leave the same members of `F` iff `P` holds wherever `L` fails in
`F`; in particular whenever `P` is constantly true on `F`. -/
theorem precondition_hidden_iff {F : Set Ω} {P L : Ω → Prop} :
    {ω ∈ F | L ω} = {ω ∈ F | P ω → L ω} ↔ ∀ ω ∈ F, ¬ L ω → P ω := by
  simp only [Set.ext_iff, Set.mem_setOf_eq, and_congr_right_iff]
  exact forall₂_congr fun ω _ => by tauto

end Cascade.Inquiry.Exclusion
