import CascadeMemory.Observation.Recovery.PotentialReadings

/-!
# Linear questions under constrained readings, and unknown reference levels

Let finitely many linear functionals each be confined to a convex set of reals: a reading confines one to a point, a
sign, a bound or a component's law to a half-line or an interval.  If the constraints can be met together, a linear
question has one value on all states that meet them iff it lies in the span of the functionals that themselves have
one value there (`determined_iff_mem_span`).  An element with several terminals is included, when its law confines
linear functions of its terminal differences.

So are junction defects that change with the operating state, when a law makes them linear in common parameters.  With a
fixed leak conductance `g x` at each junction, the defects `g x * σ k x` at potentials `σ k` sum to zero in each state,
and the values `∑ x, σ k x * (g x * σ k x)` determine the linear questions about `g` spanned by the `σ k` and their
squares.

Let each drop on a finite oriented graph, cycles included, be confined to a convex set.  If some potential meets the
constraints with the given reading, a linear question about drops is determined there iff its divergence sums to zero
over every set of unread nodes that no edge with a forced drop leaves (`constrained_iff_div`).  For nonnegative drops
`NonnegativeDrops` finds these edges and sets of nodes from the graph and the reading.

A common unknown reference level changes nothing, for any question about drops under any constraint on drops
(`determined_iff_modulo_level`), and separate unknown levels for groups of terminals add one equation a group
(`grouped_levels_iff_div`).

On a series path every vector of drops comes from a potential (`path_drops_surjective`).  With both ends read, a linear
question about drops of either sign is therefore determined by the block totals iff its coefficients are constant on
each block between consecutive read nodes (`path_determined_iff`).

Over a connected graph the drops determine the potential up to its level.  So among the potentials that given laws
allow, they determine exactly the questions that no allowed change of level alters (`question_of_differences_iff`).
With the potential itself as the question, the laws fix the absolute level iff they never allow two distinct shifts of
one potential.

Throughout, the drops are differences of a potential.  For drops measured edge by edge this is a further premise: they
must sum to zero around every cycle, which holds automatically only on graphs without cycles
(`Assembly.Ports.all_drops_potential_iff_acyclic`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PotentialReadings

theorem determined_iff_mem_span {X J : Type*} [AddCommGroup X] [Module ℝ X] [Finite J] (l : J → X →ₗ[ℝ] ℝ)
    {I : J → Set ℝ} (hI : ∀ j, Convex ℝ (I j)) (hne : ∃ x, ∀ j, l j x ∈ I j) (f : X →ₗ[ℝ] ℝ) :
    let A := {x | ∀ j, l j x ∈ I j}
    (∀ x ∈ A, ∀ y ∈ A, f x = f y) ↔ f ∈ Submodule.span ℝ (l '' {j | ∀ x ∈ A, ∀ y ∈ A, l j x = l j y}) := by
  classical
  intro A
  set T := {j | ∀ x ∈ A, ∀ y ∈ A, l j x = l j y}
  have := Fintype.ofFinite J
  constructor
  · intro h
    -- a state at which every functional that can vary is interior to its set
    have inner : ∀ s : Finset J, ∃ z ∈ A, ∀ j ∈ s, j ∉ T → l j z ∈ interior (I j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact hne.imp fun z hz => ⟨hz, by simp⟩
      | insert a s _ ih =>
        obtain ⟨z, hz, hs⟩ := ih
        by_cases ha : a ∈ T
        · exact ⟨z, hz, fun j hj hT => hs j ((Finset.mem_insert.1 hj).resolve_left fun e => hT (e ▸ ha)) hT⟩
        obtain ⟨x, hx, y, hy, hlt⟩ : ∃ x ∈ A, ∃ y ∈ A, l a x < l a y := by
          simp only [T, Set.mem_ofPred_eq, not_forall] at ha
          obtain ⟨x, hx, y, hy, hn⟩ := ha
          exact (lt_or_gt_of_ne hn).elim (fun h => ⟨x, hx, y, hy, h⟩) fun h => ⟨y, hy, x, hx, h⟩
        have mid : ∀ {u v : X}, u ∈ A → v ∈ A → midpoint ℝ u v ∈ A := fun hu hv j => by
          simpa [midpoint_eq_smul_add, mul_add] using (hI j).midpoint_mem (hu j) (hv j)
        have hm : l a (midpoint ℝ x y) ∈ interior (I a) :=
          interior_mono ((hI a).ordConnected.out (hx a) (hy a)) (by
            rw [interior_Icc]; simp only [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
            constructor <;> linarith)
        refine ⟨midpoint ℝ z (midpoint ℝ x y), mid hz (mid hx hy), fun j hj hT => ?_⟩
        have e : l j (midpoint ℝ z (midpoint ℝ x y)) =
            (1 / 2 : ℝ) • l j z + (1 / 2 : ℝ) • l j (midpoint ℝ x y) := by
          rw [midpoint_eq_smul_add, map_smul, map_add, smul_add, invOf_eq_inv, one_div]
        rw [e]
        by_cases hjs : j ∈ s
        · exact (hI j).combo_interior_self_mem_interior (hs j hjs hT) (mid hx hy j) (by norm_num) (by norm_num)
            (by norm_num)
        · obtain rfl := (Finset.mem_insert.1 hj).resolve_right hjs
          exact (hI j).combo_self_interior_mem_interior (hz j) hm (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨z, hz, hin⟩ := inner Finset.univ
    rw [Set.image_eq_range]
    refine mem_span_of_iInf_ker_le_ker fun d hd => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall] at hd ⊢
    have near : ∀ᶠ t : ℝ in nhds 0, z + t • d ∈ A := Filter.eventually_all.2 fun j => by
      by_cases hT : j ∈ T
      · exact .of_forall fun t => by simpa [hd j hT] using hz j
      · have : Filter.Tendsto (fun t : ℝ => l j z + t * l j d) (nhds 0) (nhds (l j z)) := by
          simpa using (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ => l j z + t * l j d) 0)
        exact (this.eventually (mem_interior_iff_mem_nhds.1 (hin j (Finset.mem_univ j) hT))).mono fun t ht => by
          simpa using ht
    obtain ⟨t, ht, h0⟩ := ((near.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, _).exists
    simpa [show t ≠ 0 from h0] using h _ ht z hz
  · intro hf x hx y hy
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨j, hj, rfl⟩ := hg; exact hj x hx y hy
    | zero => rfl
    | add g g' _ _ h h' => simp [h, h']
    | smul c g _ h => simp [h]

variable {V E : Type*}

/-- The potentials with reading `r` on `S` whose drop on each edge `e` lies in `I e`. -/
def compatible (head tail : E → V) (S : Set V) (r : V → ℝ) (I : E → Set ℝ) : Set (V → ℝ) :=
  {φ | (∀ v ∈ S, φ v = r v) ∧ ∀ e, φ (head e) - φ (tail e) ∈ I e}

theorem constrained_iff_div [Fintype V] [Fintype E] [DecidableEq V] (head tail : E → V) (c : E → ℝ) (S : Set V)
    (r : V → ℝ) {I : E → Set ℝ} (hI : ∀ e, Convex ℝ (I e)) (hne : (compatible head tail S r I).Nonempty) :
    let A := compatible head tail S r I
    (∀ φ ∈ A, ∀ ψ ∈ A, val head tail c φ = val head tail c ψ) ↔
      ∀ K : Finset V, (∀ v ∈ K, v ∉ S) →
        (∀ e, (∀ φ ∈ A, ∀ ψ ∈ A, φ (head e) - φ (tail e) = ψ (head e) - ψ (tail e)) → (head e ∈ K ↔ tail e ∈ K)) →
        ∑ v ∈ K, div head tail c v = 0 := by
  intro A
  constructor
  · intro h K hS hK
    let l : S ⊕ E → (V → ℝ) →ₗ[ℝ] ℝ :=
      Sum.elim (fun v => .proj v.1) fun e => .proj (head e) - .proj (tail e)
    have hA : ∀ φ, (∀ j, l j φ ∈ Sum.elim (fun v : S => {r v}) I j) ↔ φ ∈ A := fun φ => by
      simp [l, A, compatible]
    have := (determined_iff_mem_span l (I := Sum.elim (fun v : S => {r v}) I)
      (by rintro (v | e); exacts [convex_singleton _, hI e]) (hne.imp fun φ hφ => (hA φ).2 hφ)
      (∑ v, div head tail c v • .proj v)).1 (by
        simpa only [Set.mem_ofPred_eq, hA, val_eq_sum_div, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul] using h)
    have key := Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ)
      (fun v => if v ∈ K then (1 : ℝ) else 0))).2 (by
        rintro _ ⟨v | e, hj, rfl⟩
        · simpa [l] using fun hv => hS _ hv v.2
        · simp only [Set.mem_ofPred_eq, hA] at hj
          simp [l, hK e hj]) this
    simpa using key
  · intro h φ hφ ψ hψ
    rw [← sub_eq_zero, val_sub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image fun v => φ v - ψ v)
      (g := fun v => φ v - ψ v) fun v hv => Finset.mem_image_of_mem _ hv]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], ← Finset.sum_mul]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [h _ (fun v hv hS => ht ?_) fun e he => ?_, zero_mul]
    · rw [← (Finset.mem_filter.1 hv).2, hφ.1 v hS, hψ.1 v hS, sub_self]
    · have := he φ hφ ψ hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show φ (head e) - ψ (head e) = φ (tail e) - ψ (tail e) by linarith]

theorem determined_iff_modulo_level {G B : Type*} [AddCommGroup G] (head tail : E → V) (S : Set V) (D : Set (E → G))
    (q : (E → G) → B) :
    let drop := fun (φ : V → G) e => φ (head e) - φ (tail e)
    (∀ φ ψ, drop φ ∈ D → drop ψ ∈ D → (∀ v ∈ S, φ v = ψ v) → q (drop φ) = q (drop ψ)) ↔
      ∀ φ ψ, drop φ ∈ D → drop ψ ∈ D → (∃ a, ∀ v ∈ S, φ v = ψ v + a) → q (drop φ) = q (drop ψ) := by
  intro drop
  refine ⟨fun h φ ψ hφ hψ ⟨a, ha⟩ => ?_, fun h φ ψ hφ hψ e => h φ ψ hφ hψ ⟨0, by simpa using e⟩⟩
  have e : drop (fun v => ψ v + a) = drop ψ := funext fun e => add_sub_add_right_eq_sub ..
  exact e ▸ h φ _ hφ (e.symm ▸ hψ) ha

/-- The label `g v` names the group of terminals to which the node `v` belongs, or is `none`. -/
theorem grouped_levels_iff_div {J : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq J] (head tail : E → V)
    (c : E → ℝ) (g : V → Option J) :
    (∀ (φ ψ : V → ℝ) (a : J → ℝ), (∀ v, ∀ j ∈ g v, φ v = ψ v + a j) → val head tail c φ = val head tail c ψ) ↔
      (∀ v, g v = none → div head tail c v = 0) ∧ ∀ j, ∑ v with g v = some j, div head tail c v = 0 := by
  constructor
  · refine fun h => ⟨fun v hv => ?_, fun j => ?_⟩
    · have := h (Pi.single v 1) 0 0 fun w j hj => by
        rw [Pi.single_eq_of_ne (by rintro rfl; simp [hv] at hj)]; simp
      rw [← sub_eq_zero, val_sub] at this
      simpa [Pi.single_apply] using this
    · have := h (fun v => if g v = some j then 1 else 0) 0 (Pi.single j 1) fun w i hi => by
        simp [Option.mem_def.1 hi, Pi.single_apply]
      rw [← sub_eq_zero, val_sub] at this
      simpa [Finset.sum_filter] using this
  · rintro ⟨h0, hg⟩ φ ψ a h
    rw [← sub_eq_zero, val_sub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g) (g := g)
      fun v hv => Finset.mem_image_of_mem _ hv]
    refine Finset.sum_eq_zero fun o _ => ?_
    cases o with
    | none => exact Finset.sum_eq_zero fun v hv => by rw [h0 v (Finset.mem_filter.1 hv).2, zero_mul]
    | some j =>
      rw [Finset.sum_congr rfl fun v hv => by rw [h v j (Finset.mem_filter.1 hv).2, add_sub_cancel_left],
        ← Finset.sum_mul, hg, zero_mul]

theorem path_drops_surjective {n : ℕ} (d : Fin (n + 1) → ℝ) :
    ∃ φ : Fin (n + 2) → ℝ, ∀ e : Fin (n + 1), φ e.succ - φ e.castSucc = d e :=
  ⟨Fin.partialSum d, fun e => by rw [Fin.partialSum_succ, add_sub_cancel_left]⟩

theorem path_determined_iff {n : ℕ} (c : Fin (n + 1) → ℝ) {S : Set (Fin (n + 2))} (h0 : 0 ∈ S) (h1 : Fin.last _ ∈ S) :
    (∀ φ ψ : Fin (n + 2) → ℝ, (∀ v ∈ S, φ v = ψ v) →
        val Fin.succ Fin.castSucc c φ = val Fin.succ Fin.castSucc c ψ) ↔
      ∀ i : Fin n, i.succ.castSucc ∉ S → c i.castSucc = c i.succ := by
  rw [determined_iff_div]
  refine ⟨fun h i hi => sub_eq_zero.1 ((path_div_inner n c i).symm.trans (h _ hi)), fun h v => ?_⟩
  induction v using Fin.lastCases with
  | last => exact fun hv => (hv h1).elim
  | cast v =>
    cases v using Fin.cases with
    | zero => exact fun hv => (hv h0).elim
    | succ i => exact fun hv => (path_div_inner n c i).trans (sub_eq_zero.2 (h i hv))

/-- Reconstructing a potential from its differences over a connected graph loses its level and nothing else; `A` is the
set of potentials that the laws allow. -/
theorem question_of_differences_iff {G B : Type*} [AddCommGroup G] {H : SimpleGraph V} (hH : H.Connected)
    (A : Set (V → G)) (q : (V → G) → B) :
    (∀ φ ∈ A, ∀ ψ ∈ A, (∀ u v, H.Adj u v → φ v - φ u = ψ v - ψ u) → q φ = q ψ) ↔
      ∀ φ ∈ A, ∀ a : G, (fun v => φ v + a) ∈ A → q (fun v => φ v + a) = q φ := by
  refine ⟨fun h φ hφ a ha => h _ ha _ hφ fun u v _ => add_sub_add_right_eq_sub .., fun h φ hφ ψ hψ hd => ?_⟩
  obtain ⟨o⟩ := hH.nonempty
  have e : φ = fun v => ψ v + (φ o - ψ o) := by
    funext v
    obtain ⟨p⟩ := hH.preconnected o v
    induction p with
    | nil => simp
    | cons e _ ih =>
      have := sub_eq_sub_iff_add_eq_add.1 (hd _ _ e)
      rw [ih, ← sub_eq_zero, ← sub_eq_zero.2 this]
      abel
  exact (congrArg q e).trans (h ψ hψ _ (e ▸ hφ))

end Cascade.Observation.Recovery.PotentialReadings
