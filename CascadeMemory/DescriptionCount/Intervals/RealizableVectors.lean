import CascadeMemory.DescriptionCount.Intervals.FlipConnectedSets
import Cascade.DescriptionCount
import Cascade.DescriptionCount.Examples

/-!
# A005: count sets through realizable satisfaction vectors (Cascade part)

Commission A005, formalizer-1.

* `satVec I φ W`: description `x < nDesc` ↦ whether `φ` holds of `x` in `W` (the same Boolean
  `countOf` counts).
* `realizable I φ`: the satisfaction vectors of admissible worlds.
* `possibleCount_iff_mem_image`: for every input and formula, the possible counts are the count
  image of the realizable set (no hypotheses).
* `possibleCount_ordConnected_of_flipConnected`: flip-connected realizable set ⇒ gap-free count set.
* `realizable_mixClosed_of_free`: on a free family, for a unary formula and any organization, the
  realizable set is mix-closed, hence flip-connected; `possibleCount_ordConnected_of_free` recovers
  the gap-free part of `possibleCount_interval` without `choice_count_interval`, the
  global guard or acyclicity.
* `Realizable.Examples.CoupledDescriptions.realizable_coupled`: for `Icoupled`/`inGas` the
  realizable set is exactly `{00, 11}`;
  `Realizable.Examples.CoupledDescriptions.coupled_not_flipConnected`: it is not flip-connected.
-/

namespace Cascade.DescriptionCount.Intervals.Realizable

open _root_.Cascade _root_.Cascade.Answer _root_.Cascade.DescriptionCount
open Intervals

/-- The satisfaction vector of a world: declared description `x` ↦ `φ` holds of it. -/
noncomputable def satVec (I : Input) (φ : Fml) (W : World) : Fin I.nDesc → Bool :=
  fun x => @decide (fsem I W I.laws [x.val] φ) (Classical.propDecidable _)

/-- Satisfaction vectors realized by admissible worlds. -/
def realizable (I : Input) (φ : Fml) : Set (Fin I.nDesc → Bool) :=
  {v | ∃ W, Admissible I W ∧ satVec I φ W = v}

theorem cntR_eq_sum (p : ℕ → Bool) (n : ℕ) :
    cntR p n = ∑ i ∈ Finset.range n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp [cntR]
  | succ n ih => rw [cntR_succ, ih, Finset.sum_range_succ]

theorem wt_eq_sum {n : ℕ} (v : Fin n → Bool) :
    wt v = ∑ i : Fin n, if v i = true then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

/-- `countOf` is the weight of the satisfaction vector. -/
theorem countOf_eq_wt (I : Input) (φ : Fml) (W : World) :
    countOf I φ W = wt (satVec I φ W) := by
  unfold countOf
  rw [cntR_eq_sum, wt_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if @decide (fsem I W I.laws [i] φ)
      (Classical.propDecidable _) = true then 1 else 0)]
  rfl

/-- **Bridge (all inputs).** The possible counts are the count image of the realizable set. -/
theorem possibleCount_iff_mem_image (I : Input) (φ : Fml) (k : ℕ) :
    PossibleCount I φ k ↔ k ∈ wt '' realizable I φ := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨satVec I φ W, ⟨W, hW, rfl⟩, (countOf_eq_wt I φ W).symm⟩
  · rintro ⟨v, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, countOf_eq_wt I φ W⟩

theorem possibleCount_set_eq (I : Input) (φ : Fml) :
    {k | PossibleCount I φ k} = wt '' realizable I φ := by
  ext k; exact possibleCount_iff_mem_image I φ k

/-- **(A) in Cascade.** If the realizable satisfaction vectors are flip-connected, the possible
counts have no gaps. -/
theorem possibleCount_ordConnected_of_flipConnected (I : Input) (φ : Fml)
    (h : FlipConnected (realizable I φ)) : {k | PossibleCount I φ k}.OrdConnected := by
  rw [possibleCount_set_eq]; exact count_image_ordConnected_of_flipConnected _ h

/-- **Exact criterion in Cascade (a restatement).** The possible counts are gap-free iff the
realizable vectors are connected under moves changing the count by at most one. -/
theorem possibleCount_ordConnected_iff (I : Input) (φ : Fml) :
    {k | PossibleCount I φ k}.OrdConnected ↔
      ∀ a ∈ realizable I φ, ∀ b ∈ realizable I φ,
        Relation.ReflTransGen (StepLE1 wt (realizable I φ)) a b := by
  rw [possibleCount_set_eq]; exact image_ordConnected_iff wt _

/-- On an acyclic organization a unary formula's truth at `x` is `uev` of `x`'s referent. -/
theorem satVec_eq_uev {I : Input} {φ : Fml} (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true)
    (W : World) (x : Fin I.nDesc) : satVec I φ W x = uev I.org (W.ref x) φ := by
  unfold satVec
  have e := (fsem_usem I W I.laws x.val [] φ hu).trans (uev_iff I.org hc _ φ hu).symm
  by_cases hx : fsem I W I.laws [x.val] φ
  · rw [@decide_eq_true _ (Classical.propDecidable _) hx]; exact (e.mp hx).symm
  · rw [@decide_eq_false _ (Classical.propDecidable _) hx]
    cases hu' : uev I.org (W.ref x) φ
    · rfl
    · exact absurd (e.mpr hu') hx

theorem satVec_congr {I : Input} {φ : Fml} (hu : uf φ = true) {W W' : World} {x : Fin I.nDesc}
    (h : W.ref x = W'.ref x) : satVec I φ W x = satVec I φ W' x := by
  unfold satVec
  congr 1
  rw [fsem_usem I W _ _ _ φ hu, fsem_usem I W' _ _ _ φ hu, h]

/-- **(C) Free families are an instance.** The realizable set is closed under mixing. -/
theorem realizable_mixClosed_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hu : uf φ = true) : MixClosed (realizable I φ) := by
  classical
  rintro _ ⟨Wv, hWv, rfl⟩ _ ⟨Ww, hWw, rfl⟩ s
  let W : World := ⟨fun d => if h : d < I.nDesc then (if (⟨d, h⟩ : Fin I.nDesc) ∈ s then Ww.ref d
      else Wv.ref d) else Wv.ref d, fun _ => true, fun _ _ => false⟩
  refine ⟨W, (admissible_freeFamily_iff hf W).mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · by_cases hd : d < I.nDesc
    · by_cases hs : (⟨d, hd⟩ : Fin I.nDesc) ∈ s
      · simp only [W, hd, hs, dite_true, ite_true]; exact hWw.dom d
      · simp only [W, hd, hs, dite_true, ite_false]; exact hWv.dom d
    · simp only [W, hd, dite_false]; exact hWv.dom d
  · funext x
    by_cases hs : x ∈ s
    · simp only [mix, hs, ite_true]; exact satVec_congr hu (by simp [W, hs])
    · simp only [mix, hs, ite_false]; exact satVec_congr hu (by simp [W, hs])

theorem realizable_flipConnected_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hu : uf φ = true) : FlipConnected (realizable I φ) :=
  flipConnected_of_mixClosed _ (realizable_mixClosed_of_free hf hu)

/-- **Gap-free part of `possibleCount_interval`, recovered from (A).** Neither the global guard nor
acyclicity is needed, and `choice_count_interval` is not used. -/
theorem possibleCount_ordConnected_of_free {I : Input} {φ : Fml} (hf : freeFamily I = true)
    (hu : uf φ = true) :
    {k | PossibleCount I φ k}.OrdConnected :=
  possibleCount_ordConnected_of_flipConnected I φ (realizable_flipConnected_of_free hf hu)

/-! ## The coupled example -/

namespace Examples.CoupledDescriptions
open _root_.Cascade.DescriptionCount.Examples

theorem possible0 : PossibleCount Icoupled inGas 0 := by
  let W : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
  refine ⟨W, ⟨fun d => ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Icoupled.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Icoupled] at hd; omega
      rcases this with rfl | rfl <;> decide
    · simp [hd, W]
  · intro d b _ h; simp [W] at h
  · intro c hc
    simp only [Icoupled, List.mem_singleton] at hc
    subst hc
    simp [fsem, W]
  · intro r hr; simp [Icoupled] at hr
  · rw [countOf_coupled]; decide

theorem possible2 : PossibleCount Icoupled inGas 2 := by
  let W : World := ⟨fun d => if d < 2 then some 0 else none, fun _ => true, fun _ _ => false⟩
  refine ⟨W, ⟨fun d => ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Icoupled.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Icoupled] at hd; omega
      rcases this with rfl | rfl <;> decide
    · have hd2 : ¬ d < 2 := by simpa [Icoupled] using hd
      simp [hd, W, hd2]
  · intro d b _ _; rfl
  · intro c hc
    simp only [Icoupled, List.mem_singleton] at hc
    subst hc
    simp [fsem, Tm.eval, W]
  · intro r hr; simp [Icoupled] at hr
  · rw [countOf_coupled]; decide

theorem not_possible1 : ¬ PossibleCount Icoupled inGas 1 :=
  interval_wrong_when_coupled.2.1

/-- The coupled count set is not gap-free. -/
theorem coupled_not_ordConnected : ¬ {k | PossibleCount Icoupled inGas k}.OrdConnected := by
  intro h
  obtain h1 := h.out (show PossibleCount Icoupled inGas 0 from possible0)
    (show PossibleCount Icoupled inGas 2 from possible2) (show (1:ℕ) ∈ Set.Icc 0 2 by simp)
  exact not_possible1 h1

/-- **(C), coupled case.** The realizable set is not flip-connected (by (A), contrapositively). -/
theorem coupled_not_flipConnected : ¬ FlipConnected (realizable Icoupled inGas) :=
  fun h => coupled_not_ordConnected (possibleCount_ordConnected_of_flipConnected _ _ h)

theorem interval_overstates_one_description :
    let I : Input := ⟨1, [[some 0, none]], heaterOrg, [], [], [.denotes (.d 0)], []⟩
    intervalCounts ⟨I, inGas⟩ = .answer (.possible [0, 1]) ∧ ∀ k, PossibleCount I inGas k ↔ k = 1 := by
  intro I
  have hc : ∀ W, Admissible I W → countOf I inGas W = 1 := fun W hW => by
    have h0 := hW.dom 0
    have hd := hW.cons _ (List.mem_singleton_self _)
    have e0 : I.candOf 0 = [some 0, none] := by decide
    simp only [e0, List.mem_cons, List.not_mem_nil, or_false] at h0
    simp only [fsem, Tm.eval] at hd
    have hr : W.ref 0 = some 0 := h0.resolve_right (by rintro h; simp [h] at hd)
    have : fsem I W I.laws [0] inGas := (fsem_usem I W I.laws 0 [] inGas uf_inGas).2
      ((uev_iff heaterOrg (by decide) _ inGas uf_inGas).1 (by rw [hr]; decide))
    show cntR _ 1 = 1
    simp [cntR, this]
  refine ⟨by decide, fun k => ⟨fun ⟨W, hW, h⟩ => h ▸ hc W hW, ?_⟩⟩
  rintro rfl
  have hW : Admissible I ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩ := by
    refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => by simp [I] at hr⟩
    · by_cases h : d = 0 <;> simp [Input.candOf, I, h]
    · obtain rfl := List.mem_singleton.1 hc
      simp [fsem, Tm.eval]
  exact ⟨_, hW, hc _ hW⟩

/-- **(C), coupled case, exactly.** The realizable satisfaction vectors are `{00, 11}`.  Each description alone can be true
or false, so the product of the marginals is all four vectors, and `intervalCounts` publishes the counts of that product:
the recombined marginals overstate the joint family by `01` and `10`.  (`intervalCounts` reads the candidate lists, which
here give the marginals of the admissible family; under a constraint they can be larger, and then the interval is wrong
for a single description: `interval_overstates_one_description`.) -/
theorem realizable_coupled :
    realizable Icoupled inGas = ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by
  have hw1 : ∀ v : Fin 2 → Bool, wt v ≠ 1 → v = ![false, false] ∨ v = ![true, true] := by
    decide
  have hw0 : ∀ v : Fin 2 → Bool, wt v = 0 → v = ![false, false] := by decide
  have hw2 : ∀ v : Fin 2 → Bool, wt v = 2 → v = ![true, true] := by decide
  ext v
  show v ∈ realizable Icoupled inGas ↔ v = ![false, false] ∨ v = ![true, true]
  constructor
  · intro hv
    apply hw1 v
    intro e
    exact not_possible1 ((possibleCount_iff_mem_image _ _ 1).mpr ⟨v, hv, e⟩)
  · rintro (rfl | rfl)
    · obtain ⟨u, hu, e⟩ := (possibleCount_iff_mem_image _ _ 0).mp possible0
      have := hw0 u e
      rw [← this]; exact hu
    · obtain ⟨u, hu, e⟩ := (possibleCount_iff_mem_image _ _ 2).mp possible2
      have := hw2 u e
      rw [← this]; exact hu

end Examples.CoupledDescriptions

end Cascade.DescriptionCount.Intervals.Realizable
