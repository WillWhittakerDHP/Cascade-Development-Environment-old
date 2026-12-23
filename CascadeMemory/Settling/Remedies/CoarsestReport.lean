import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Coarsest sufficient reports

If some response exists, then over a finite `Γ` whose singletons are all settleable, a coarsest sufficient report exists
iff the maximal settleable subsets of `Γ` are pairwise equal or disjoint (`exists_coarsest_iff`).  The forward direction
needs none of these hypotheses (`maxSettleableDisjoint_of_coarsest`); for the converse, the report sends each case to
the maximal settleable set that contains it.  The same holds with any family of sets that is closed under subsets and
has the empty set and the singletons in place of the settleable sets (`exists_coarsest_fibres_iff`).

If each case of `Γ` has exactly one acceptable response, the report of that response is coarsest sufficient at allowance
`0`, whether or not `Γ` is finite (`answer_coarsestSufficient`).  For parity with one reading the maximal settleable
sets are not pairwise disjoint (`Parity.not_maxSettleableDisjoint`).
-/

namespace Cascade.Settling.Remedies

open Settling

variable {X Y ι O : Type}

/-- `S` is a maximal settleable subset of `Γ` (with access `A`, allowance `n`). -/
def MaxSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    (S : Set X) : Prop :=
  Maximal (fun S' : Set X => S' ⊆ Γ ∧ Settleable R t A n S') S

/-- `L` is a coarsest sufficient report on `Γ`: it suffices, and every sufficient report (of any
type) refines it on `Γ`. -/
def CoarsestSufficient (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    {β : Type} (L : X → β) : Prop :=
  ReportSuffices R t A n Γ L ∧
    ∀ (γ : Type) (g : X → γ), ReportSuffices R t A n Γ g →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x'

/-- The maximal settleable subsets of `Γ` are pairwise equal or disjoint. -/
def MaxSettleableDisjoint (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∀ M M', MaxSettleable R t A n Γ M → MaxSettleable R t A n Γ M' → M = M' ∨ Disjoint M M'

theorem exists_maxSettleable_superset {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} (hΓ : Γ.Finite) {S : Set X} (hS : S ⊆ Γ) (hset : Settleable R t A n S) :
    ∃ M, S ⊆ M ∧ MaxSettleable R t A n Γ M := by
  have hfin : {S' : Set X | S' ⊆ Γ ∧ Settleable R t A n S'}.Finite :=
    hΓ.finite_subsets.subset fun _ h => h.1
  obtain ⟨M, hSM, hM⟩ := hfin.exists_le_maximal (a := S) ⟨hS, hset⟩
  exact ⟨M, hSM, hM⟩

theorem singleton_of_reportSuffices {β : Type} {R : X → Y → Prop} {t : ι → X → O}
    {A : Set ι} {n : ℕ} {Γ : Set X} {L : X → β} (h : ReportSuffices R t A n Γ L) :
    ∀ x ∈ Γ, Settleable R t A n {x} := by
  intro x hx
  refine settleable_mono _ _ subset_rfl le_rfl ?_ (h (L x))
  intro z hz; rw [hz]; exact ⟨hx, rfl⟩

theorem maxSettleableDisjoint_of_coarsest {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {n : ℕ} {Γ : Set X} {β : Type} {L : X → β} (hL : CoarsestSufficient R t A n Γ L) :
    MaxSettleableDisjoint R t A n Γ := by
  classical
  have hsing : ∀ x ∈ Γ, Settleable R t A n {x} := singleton_of_reportSuffices hL.1
  -- `L` is constant on every maximal settleable set.
  have hconst : ∀ M, MaxSettleable R t A n Γ M → ∀ x ∈ M, ∀ x' ∈ M, L x = L x' := by
    intro M hM x hx x' hx'
    let g : X → Option X := fun z => if z ∈ M then none else some z
    have hg : ReportSuffices R t A n Γ g := by
      intro c
      cases c with
      | none =>
          refine settleable_mono _ _ subset_rfl le_rfl ?_ hM.1.2
          rintro z ⟨-, hz⟩
          by_contra h; simp [g, h] at hz
      | some w =>
          by_cases hw : w ∈ Γ
          · refine settleable_mono _ _ subset_rfl le_rfl ?_ (hsing w hw)
            rintro z ⟨-, hz⟩
            by_cases h : z ∈ M
            · simp [g, h] at hz
            · simp [g, h] at hz; exact hz
          · refine settleable_mono (Γ := (∅ : Set X)) _ _ subset_rfl le_rfl ?_
              (settleable_mono _ _ subset_rfl le_rfl (Set.empty_subset _) (hsing x (hM.1.1 hx)))
            rintro z ⟨hzΓ, hz⟩
            by_cases h : z ∈ M
            · simp [g, h] at hz
            · simp [g, h] at hz; subst hz; exact (hw hzΓ).elim
    exact hL.2 _ g hg x (hM.1.1 hx) x' (hM.1.1 hx') (by simp [g, hx, hx'])
  -- The fibre of `L` through a point of `M` contains `M`, hence equals it.
  have hfib : ∀ M, MaxSettleable R t A n Γ M → ∀ x ∈ M, fibre L Γ (L x) = M := by
    intro M hM x hx
    have hsub : M ⊆ fibre L Γ (L x) := fun z hz => ⟨hM.1.1 hz, hconst M hM z hz x hx⟩
    have hP : fibre L Γ (L x) ⊆ Γ ∧ Settleable R t A n (fibre L Γ (L x)) :=
      ⟨fun z hz => hz.1, hL.1 _⟩
    exact Set.Subset.antisymm (hM.2 hP hsub) hsub
  intro M M' hM hM'
  by_cases h : Disjoint M M'
  · exact Or.inr h
  · left
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp h
    rw [← hfib M hM x hx, hfib M' hM' x hx']

theorem exists_coarsest_iff [Inhabited Y] {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {n : ℕ} {Γ : Set X} (hΓ : Γ.Finite) (hsing : ∀ x ∈ Γ, Settleable R t A n {x}) :
    (∃ (β : Type) (L : X → β), CoarsestSufficient R t A n Γ L) ↔
      MaxSettleableDisjoint R t A n Γ := by
  refine ⟨fun ⟨_, _, hL⟩ => maxSettleableDisjoint_of_coarsest hL, fun hdis => ?_⟩
  classical
  have hex : ∀ x ∈ Γ, ∃ M, x ∈ M ∧ MaxSettleable R t A n Γ M := by
    intro x hx
    obtain ⟨M, hxM, hM⟩ :=
      exists_maxSettleable_superset hΓ (Set.singleton_subset_iff.mpr hx) (hsing x hx)
    exact ⟨M, hxM rfl, hM⟩
  let L : X → Set X := fun x => if hx : x ∈ Γ then Classical.choose (hex x hx) else ∅
  have hLspec : ∀ x (hx : x ∈ Γ), x ∈ L x ∧ MaxSettleable R t A n Γ (L x) := by
    intro x hx
    simp only [L, hx, ↓reduceDIte]
    exact Classical.choose_spec (hex x hx)
  -- any maximal settleable set containing `x` is `L x`
  have huniq : ∀ x (hx : x ∈ Γ) M, x ∈ M → MaxSettleable R t A n Γ M → M = L x := by
    intro x hx M hxM hM
    rcases hdis M (L x) hM (hLspec x hx).2 with h | h
    · exact h
    · exact (Set.disjoint_left.mp h hxM (hLspec x hx).1).elim
  refine ⟨Set X, L, ?_, ?_⟩
  · intro b
    by_cases hb : ∃ x₀ ∈ Γ, L x₀ = b
    · obtain ⟨x₀, hx₀, rfl⟩ := hb
      refine settleable_mono _ _ subset_rfl le_rfl ?_ (hLspec x₀ hx₀).2.1.2
      rintro z ⟨hz, hLz⟩
      rw [← hLz]; exact (hLspec z hz).1
    · refine settleable_mono _ _ subset_rfl le_rfl ?_ (settleable_empty R t A n)
      rintro z ⟨hz, rfl⟩; exact hb ⟨z, hz, rfl⟩
  · intro γ g hg x hx x' hx' hgx
    have hG : fibre g Γ (g x) ⊆ Γ := fun z hz => hz.1
    obtain ⟨M, hGM, hM⟩ := exists_maxSettleable_superset hΓ hG (hg (g x))
    rw [← huniq x hx M (hGM ⟨hx, rfl⟩) hM, ← huniq x' hx' M (hGM ⟨hx', hgx.symm⟩) hM]

theorem settleable_singleton_of_total {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {x : X} (h : ∃ y, R x y) : Settleable R t A n {x} := by
  obtain ⟨y, hy⟩ := h
  exact ⟨.done y, trivial, fun z hz => by rw [hz]; exact hy⟩

theorem answer_coarsestSufficient {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {Γ : Set X}
    {f : X → Y} (hf : ∀ x ∈ Γ, R x (f x) ∧ ∀ y, R x y → y = f x) :
    CoarsestSufficient R t A 0 Γ f := by
  refine ⟨fun y => ⟨.done y, trivial, ?_⟩, ?_⟩
  · rintro x ⟨hx, rfl⟩; exact (hf x hx).1
  · intro γ g hg x hx x' hx' hgx
    obtain ⟨σ, hw, hs⟩ := hg (g x)
    cases σ with
    | done y =>
        rw [← (hf x hx).2 y (hs x ⟨hx, rfl⟩), ← (hf x' hx').2 y (hs x' ⟨hx', hgx.symm⟩)]
    | ask i k => exact hw.elim

theorem answer_maxSettleableDisjoint {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {Γ : Set X} {f : X → Y} (hf : ∀ x ∈ Γ, R x (f x) ∧ ∀ y, R x y → y = f x) :
    MaxSettleableDisjoint R t A 0 Γ :=
  maxSettleableDisjoint_of_coarsest (answer_coarsestSufficient hf)

theorem Parity.not_maxSettleableDisjoint :
    ¬ MaxSettleableDisjoint Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t Set.univ 1
      (Set.univ : Set Examples.TwoSwitchParity.Case) := by
  intro h
  obtain ⟨β, L, hL⟩ := (exists_coarsest_iff (Set.toFinite _)
    (fun x _ => settleable_singleton_of_total ⟨xor x.1 x.2, rfl⟩)).2 h
  exact Examples.TwoSwitchParity.no_coarsest_sufficient_report
    ⟨β, L, hL.1, fun γ g hg c c' hc => hL.2 γ g hg c trivial c' trivial hc⟩

theorem pairwiseDisjoint_maximal_of_coarsest_fibres {Γ : Set X} {𝓘 : Set (Set X)} (hI : IsLowerSet 𝓘) {β : Type}
    {L : X → β} (hL : ∀ b, fibre L Γ b ∈ 𝓘) (h : ∀ (γ : Type) (g : X → γ), (∀ c, fibre g Γ c ∈ 𝓘) →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x') : {M | Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M}.PairwiseDisjoint id := by
  classical
  have hfib : ∀ M, Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M → ∀ x ∈ M, M = fibre L Γ (L x) := by
    intro M hM x hx
    refine hM.eq_of_le ⟨fun z hz => hz.1, hL _⟩ fun z hz => ⟨hM.1.1 hz, ?_⟩
    refine h (Option X) (fun z => if z ∈ M then none else some z) (fun c => ?_) z (hM.1.1 hz) x (hM.1.1 hx)
      (by simp [hx, hz])
    cases c with
    | none =>
      refine hI ?_ hM.1.2
      rintro w ⟨-, hw⟩
      by_contra hwM
      simp [hwM] at hw
    | some w =>
      refine hI ?_ (hL (L w))
      rintro v ⟨hv, hvw⟩
      by_cases hvM : v ∈ M
      · simp [hvM] at hvw
      · obtain rfl : v = w := by simpa [hvM] using hvw
        exact ⟨hv, rfl⟩
  exact fun M hM M' hM' hne => Set.disjoint_left.2 fun x hx hx' =>
    hne ((hfib M hM x hx).trans (hfib M' hM' x hx').symm)

theorem exists_coarsest_fibres_iff {Γ : Set X} (hΓ : Γ.Finite) {𝓘 : Set (Set X)} (hI : IsLowerSet 𝓘) (h0 : ∅ ∈ 𝓘)
    (h1 : ∀ x ∈ Γ, {x} ∈ 𝓘) :
    (∃ (β : Type) (L : X → β), (∀ b, fibre L Γ b ∈ 𝓘) ∧ ∀ (γ : Type) (g : X → γ), (∀ c, fibre g Γ c ∈ 𝓘) →
      ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → L x = L x') ↔
      {M | Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M}.PairwiseDisjoint id := by
  refine ⟨fun ⟨β, L, hL, h⟩ => pairwiseDisjoint_maximal_of_coarsest_fibres hI hL h, fun hd => ?_⟩
  have hex {S : Set X} (hS : S ⊆ Γ) (hS' : S ∈ 𝓘) : ∃ M, S ⊆ M ∧ Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M :=
    (hΓ.finite_subsets.subset fun _ h => h.1 : {S : Set X | S ⊆ Γ ∧ S ∈ 𝓘}.Finite).exists_le_maximal ⟨hS, hS'⟩
  have hM : ∀ x, ∃ M, x ∈ Γ → x ∈ M ∧ Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M := fun x => by
    by_cases hx : x ∈ Γ
    · obtain ⟨M, hxM, hM⟩ := hex (Set.singleton_subset_iff.2 hx) (h1 x hx)
      exact ⟨M, fun _ => ⟨hxM rfl, hM⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose L hL using hM
  have huniq {x M} (hx : x ∈ Γ) (hxM : x ∈ M) (hM : Maximal (fun S => S ⊆ Γ ∧ S ∈ 𝓘) M) : L x = M :=
    hd.elim_set (hL x hx).2 hM x (hL x hx).1 hxM
  refine ⟨Set X, L, fun b => ?_, fun γ g hg x hx x' hx' e => ?_⟩
  · obtain hb | ⟨x, hx, rfl⟩ := (fibre L Γ b).eq_empty_or_nonempty
    · rwa [hb]
    · exact hI (fun z hz => hz.2 ▸ (hL z hz.1).1) (hL x hx).2.1.2
  · obtain ⟨M, hgM, hM⟩ := hex (S := fibre g Γ (g x)) (fun z hz => hz.1) (hg _)
    rw [huniq hx (hgM ⟨hx, rfl⟩) hM, huniq hx' (hgM ⟨hx', e.symm⟩) hM]

end Cascade.Settling.Remedies
