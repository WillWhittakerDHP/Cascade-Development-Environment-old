import CascadeMemory.Withdrawal.Windows.JointField

/-!
# Windows that change with a withdrawal

Changing the windows can only lose configurations after every withdrawal iff no window comes to allow a reading,
attained in the carrier, that it did not allow (`J_subset_iff`). So two families of windows have the same joint set
after every withdrawal iff corresponding windows allow the same attained readings, and nothing coarser is enough.
Having the same joint set while nothing is withdrawn is not enough (`same_undropped_gains`).

A window may be derived from items, so that withdrawing items changes what it allows. Suppose that the rules of
different windows are chosen independently and that each window may follow the rule that always allows everything. Then
records kept window by window give the joint set after every withdrawal of items iff the record of each window
determines which attained readings that window allows after every withdrawal (`derived_records_iff`). When the rules
of different windows depend on one another, as when each window is reduced to the readings of the joint set, records
that determine this are still enough, but they need not be necessary: if two windows always follow the same rule, a
record of the first alone gives every joint set.

A relation between interface values and readings is one that some windows with given scopes leave iff one
configuration of the carrier can be chosen for each of its pairs so that the windows cut down to these configurations
leave no further pair (`exists_windows_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows

variable {X ι W : Type} {Γ : Set X} {π : ι → X → W}

theorem J_subset_iff {E E' : ι → Set W} :
    (∀ D, J Γ π E' D ⊆ J Γ π E D) ↔ ∀ i, ∀ x ∈ Γ, π i x ∈ E' i → π i x ∈ E i := by
  refine ⟨fun h i x hx hi => (h {i}ᶜ ⟨hx, fun j hj => ?_⟩).2 i (by simp),
    fun h D x hx => ⟨hx.1, fun i hi => h i x hx.1 (hx.2 i hi)⟩⟩
  obtain rfl : j = i := by simpa using hj
  exact hi

theorem same_undropped_gains :
    let π : Bool → Bool → Bool := fun _ => id
    let E : Bool → Set Bool := fun _ => {true}
    let E' : Bool → Set Bool := fun i => if i then {true} else Set.univ
    J Set.univ π E' ∅ = J Set.univ π E ∅ ∧ J Set.univ π E {true} ⊂ J Set.univ π E' {true} := by
  simp [J, Set.ssubset_iff_subset_ne, Set.ext_iff]

/-- `rules i` are the rules that window `i` may follow: `e Y` is what the rule `e` allows after the items in `Y` are
withdrawn, and everything if that withdraws the window itself.  `m i` is the record kept of window `i`. -/
theorem derived_records_iff {P : Type} {C : ι → Type} {rules : ι → Set (Set P → Set W)}
    (h1 : ∀ i, (fun _ => Set.univ) ∈ rules i) (m : ∀ i, (Set P → Set W) → C i) :
    (∀ E E' : ι → Set P → Set W, (∀ i, E i ∈ rules i) → (∀ i, E' i ∈ rules i) → (∀ i, m i (E i) = m i (E' i)) →
      ∀ Y, J Γ π (E · Y) ∅ = J Γ π (E' · Y) ∅) ↔
        ∀ i, ∀ e ∈ rules i, ∀ e' ∈ rules i, m i e = m i e' → ∀ Y, ∀ x ∈ Γ, π i x ∈ e Y ↔ π i x ∈ e' Y := by
  classical
  constructor
  · intro h i e he e' he' hm Y x hx
    have key := h (Function.update (fun _ _ => Set.univ) i e) (Function.update (fun _ _ => Set.univ) i e')
      (fun j => by obtain rfl | hj := eq_or_ne j i <;> simp [*])
      (fun j => by obtain rfl | hj := eq_or_ne j i <;> simp [*])
      (fun j => by obtain rfl | hj := eq_or_ne j i <;> simp [*]) Y
    have mem (e : Set P → Set W) :
        x ∈ J Γ π (fun j => Function.update (fun _ _ => Set.univ) i e j Y) ∅ ↔ π i x ∈ e Y := by
      refine ⟨fun h => by simpa using h.2 i (Set.notMem_empty i), fun h => ⟨hx, fun j _ => ?_⟩⟩
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    rw [← mem, ← mem, key]
  · intro h E E' hE hE' hm Y
    ext x
    exact and_congr_right fun hx => forall₂_congr fun i _ => h i _ (hE i) _ (hE' i) (hm i) Y x hx

theorem exists_windows_iff {T U : Type} {σ : X → T} {q : X → U} {R : Set (T × U)} :
    (∃ E, rel σ q (J Γ π E ∅) = R) ↔
      ∃ w ⊆ Γ, Set.BijOn (fun x => (σ x, q x)) w R ∧ rel σ q (J Γ π (fun i => π i '' w) ∅) ⊆ R := by
  constructor
  · rintro ⟨E, rfl⟩
    obtain ⟨w, hw, hb⟩ := (Set.surjOn_image (fun x => (σ x, q x)) (J Γ π E ∅)).exists_bijOn_subset
    refine ⟨w, fun x hx => (hw hx).1, hb, Set.image_mono (J_subset_iff.2 ?_ ∅)⟩
    rintro i x - ⟨y, hy, e⟩
    exact e ▸ (hw hy).2 i (Set.notMem_empty i)
  · rintro ⟨w, hw, hb, h⟩
    refine ⟨_, h.antisymm (hb.image_eq ▸ Set.image_mono fun x hx => ⟨hw hx, fun i _ => ⟨x, hx, rfl⟩⟩)⟩

end Cascade.Withdrawal.Windows
