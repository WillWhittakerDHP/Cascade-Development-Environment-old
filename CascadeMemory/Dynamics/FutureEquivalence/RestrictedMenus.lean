import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation

/-!
# Which reports can be accepted, and which withdrawn

Contents are accepted or denied from `C` under any label, and only labels in `Λ` can be withdrawn (`Menu C Λ`;
`AccNeg` is `Λ = ∅` and `Full` is `Λ = univ`).

* If the finite conjunctions of contents separate latent families, future equivalence is equality of the families after
  every finite withdrawal from `Λ` (`fut_menu_iff`).
* If every content speaks only of what is observed, it is equality of the observations after these withdrawals
  (`fut_menu_iff_obs`).
* Readings of any one node of the pressure path separate, since the observed drops give back the inlet pressure
  (`pressure_node_separating`).  Reports of drops alone do not (`drops_miss_inlet`).
* With several occasions the latent points are tuples.  Finite conjunctions of node readings on every
  occasion separate their families whatever is observed, also when contents that relate occasions are added
  (`occasions_separating`).
* States with the same joint content under each label are future equivalent (`fut_of_label_meets`).  Under one
  label the contradictory readings 60 and 61 of a node have the same futures as 60 and 62 (`fut_contradictory`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

open Assembly.Ports (Latent base pressure)

variable {X Y L : Type*}

/-- Accept or deny contents in `C` under any label; withdraw labels in `Λ`. -/
def Menu (C : Set (Set X)) (Λ : Set L) : Op L X → Prop
  | .acc _ φ => φ ∈ C
  | .neg _ φ => φ ∈ C
  | .wd l => l ∈ Λ

/-- The conjunctions of finitely many contents. -/
def FiniteMeets (C : Set (Set X)) : Set (Set X) := {φ | ∃ s : List (Set X), (∀ ψ ∈ s, ψ ∈ C) ∧ φ = {x | ∀ ψ ∈ s, x ∈ ψ}}

theorem separating_meets_of_fibres {ι : Type*} [Finite ι] {Z : ι → Type*} (B : Set X) {C : Set (Set X)} (π : X → Y)
    (σ : ∀ i, X → Z i) (hinj : ∀ x y, (∀ i, σ i x = σ i y) → π x = π y → x = y) (hC : ∀ i z, {x | σ i x = z} ∈ C) :
    Separating B (FiniteMeets C) π := by
  cases nonempty_fintype ι
  refine separating_of_fibres B _ π (fun x i => σ i x) (fun x y h => hinj x y (congrFun h)) fun z =>
    ⟨Finset.univ.toList.map fun i => {x | σ i x = z i}, by simpa using fun i => hC i (z i), ?_⟩
  ext x
  simp [funext_iff]

variable [DecidableEq L] {B : Set X} {π : X → Y} {C : Set (Set X)} {Λ : Set L} {S S' : State L X}

theorem wdSet_subset {w : List (Op L X)} (hw : ∀ o ∈ w, Menu C Λ o) : ↑(wdSet w) ⊆ Λ := by
  induction w with
  | nil => simp [wdSet]
  | cons o w ih =>
    have := ih fun o ho => hw o (.tail _ ho)
    cases o with
    | wd l => simpa [wdSet, Set.insert_subset_iff] using ⟨hw _ (.head _), this⟩
    | _ => exact this

theorem fut_menu_of_remove (h : ∀ W : Finset L, ↑W ⊆ Λ → Fam B (remove S W) = Fam B (remove S' W)) :
    Fut B π (Menu C Λ) S S' := fun w hw => by simp only [obs, Fam_run, h _ (wdSet_subset hw)]

theorem fut_menu_iff [Nonempty L] (hsep : Separating B (FiniteMeets C) π) :
    Fut B π (Menu C Λ) S S' ↔ ∀ W : Finset L, ↑W ⊆ Λ → Fam B (remove S W) = Fam B (remove S' W) := by
  refine ⟨fun h W hW => hsep _ _ (Fam_subset B _) (Fam_subset B _) ?_, fut_menu_of_remove⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  let accs : List (Op L X) := s.map (.acc l)
  have h₀ : wdSet accs = ∅ ∧ added accs = s.map (⟨l, ·, true⟩) := by
    clear hs; induction s with
    | nil => exact ⟨rfl, rfl⟩
    | cons φ s ih => exact ⟨ih.1, by simp only [accs, List.map_cons, added] at ih ⊢; simp [ih.1, ih.2]⟩
  have h₁ (ls : List L) : wdSet (ls.map .wd ++ accs) = ls.toFinset ∧ added (ls.map .wd ++ accs) = added accs := by
    induction ls with
    | nil => simp [h₀.1]
    | cons a ls ih => simp [wdSet, added, ih]
  have := h (W.toList.map .wd ++ accs) (by
    simp only [accs, List.mem_append, List.mem_map, Finset.mem_toList]
    rintro _ (⟨a, ha, rfl⟩ | ⟨φ, hφ, rfl⟩)
    exacts [hW ha, hs φ hφ])
  simpa [obs, Fam_run, h₁, h₀, addedSet, Lit.holds] using this

theorem fut_menu_iff_obs (hC : ∀ φ ∈ C, ∃ ψ, φ = π ⁻¹' ψ) :
    Fut B π (Menu C Λ) S S' ↔ ∀ W : Finset L, ↑W ⊆ Λ → obs B π (remove S W) = obs B π (remove S' W) := by
  constructor
  · intro h W hW
    have h₁ (ls : List L) : wdSet (ls.map (.wd (X := X))) = ls.toFinset ∧ added (ls.map (.wd (X := X))) = [] := by
      induction ls with
      | nil => simp [wdSet, added]
      | cons a ls ih => simp [wdSet, added, ih]
    have := h (W.toList.map .wd) (by simpa [Menu] using fun a ha => hW ha)
    simpa [obs, Fam_run, h₁, addedSet] using this
  · intro h w hw
    have hA : ∃ ψ, addedSet w = π ⁻¹' ψ := by
      have (t) (ht : t ∈ added w) : t.φ ∈ C := by
        clear h; induction w with
        | nil => cases ht
        | cons o w ih =>
          have ih := ih fun o ho => hw o (.tail _ ho)
          have ho := hw o (.head _)
          cases o <;> simp only [added, List.mem_append] at ht
          case wd => exact ih ht
          all_goals
            rcases ht with ht | ht
            · split_ifs at ht
              · cases ht
              · exact List.mem_singleton.1 ht ▸ ho
            · exact ih ht
      have hs (x y : X) (hxy : π x = π y) (hx : x ∈ addedSet w) : y ∈ addedSet w := fun t ht => by
        obtain ⟨ψ, hψ⟩ := hC _ (this t ht)
        have := hx t ht
        cases hp : t.pol <;> simpa [Lit.holds, hp, hψ, hxy] using this
      exact ⟨π '' addedSet w, (Set.subset_preimage_image _ _).antisymm fun y ⟨x, hx, e⟩ => hs x y e hx⟩
    obtain ⟨ψ, hψ⟩ := hA
    simp only [obs, Fam_run, hψ, Set.image_inter_preimage] at h ⊢
    rw [h _ (wdSet_subset hw)]

theorem fut_of_label_meets (A : Op L X → Prop)
    (h : ∀ x l, (∀ t ∈ S, t.label = l → x ∈ t.holds) ↔ ∀ t ∈ S', t.label = l → x ∈ t.holds) : Fut B π A S S' := by
  refine fut_of_remove B π A fun W => ?_
  have (T : State L X) (x : X) : x ∈ Fam B (remove T W) ↔ x ∈ B ∧ ∀ l ∉ W, ∀ t ∈ T, t.label = l → x ∈ t.holds := by
    simp only [Fam, Set.mem_setOf_eq, mem_remove]
    exact and_congr_right fun _ => ⟨fun h l hl t ht e => h t ⟨ht, e ▸ hl⟩, fun h t ht => h _ ht.2 t ht.1 rfl⟩
  ext x
  simp only [this, h]

/-! ## The pressure path -/

theorem fut_contradictory (A : Op Label Latent → Prop) :
    [rep .a (.node 0) 60, rep .a (.node 0) 61] ≠ [rep .a (.node 0) 60, rep .a (.node 0) 62] ∧
      Fut base Prod.snd A [rep .a (.node 0) 60, rep .a (.node 0) 61] [rep .a (.node 0) 60, rep .a (.node 0) 62] := by
  constructor
  · intro h
    have := (Set.ext_iff.1 (congrArg Lit.φ (List.cons.inj (List.cons.inj h).2).1) (61, 0)).1
    norm_num [rep, Assembly.Ports.Quantity.eval] at this
  · refine fut_of_label_meets A fun x l => ?_
    by_cases hl : Label.a = l
    · simp only [List.forall_mem_cons, rep, hl, Lit.holds, Assembly.Ports.Quantity.eval]
      norm_num
      intro h
      constructor <;> intro h' <;> linarith
    · simp [rep, hl]

theorem pressure_node_separating (k : Fin 4) : Separating base {φ | ∃ r, φ = {x | pressure x k = r}} Prod.snd :=
  separating_of_fibres _ _ _ (pressure · k) (fun x y h₁ h₂ => Prod.ext (by fin_cases k <;> simpa [h₂] using h₁) h₂)
    fun r => ⟨r, rfl⟩

theorem drops_miss_inlet {C : Set (Set Latent)} (hC : ∀ φ ∈ C, ∃ ψ, φ = Prod.snd ⁻¹' ψ) :
    Fut base Prod.snd (Menu C ∅) [rep .a (.node 0) 60] [rep .a (.node 0) 61] ∧
      Fam base [rep .a (.node 0) 60] ≠ Fam base [rep .a (.node 0) 61] := by
  constructor
  · refine (fut_menu_iff_obs hC).2 fun W hW => ?_
    obtain rfl : W = ∅ := by simpa using hW
    ext d
    simp [obs, Fam, base, rep, Lit.holds, Assembly.Ports.Quantity.eval]
  · intro h
    have := (Set.ext_iff.1 h (60, 0)).1 (by simp [Fam, base, rep, Lit.holds, Assembly.Ports.Quantity.eval])
    norm_num [Fam, rep, Lit.holds, Assembly.Ports.Quantity.eval] at this

theorem occasions_separating {Ω : Type*} [Finite Ω] (B : Set (Ω → Latent)) {C : Set (Set (Ω → Latent))}
    (hC : ∀ ω k r, {u | pressure (u ω) k = r} ∈ C) (π : (Ω → Latent) → Y) : Separating B (FiniteMeets C) π := by
  refine separating_meets_of_fibres (ι := Ω × Fin 4) B π (fun i u => pressure (u i.1) i.2) (fun u v h _ => ?_)
    fun i => hC i.1 i.2
  funext ω
  have h₀ := h (ω, 0); have h₁ := h (ω, 1); have h₂ := h (ω, 2); have h₃ := h (ω, 3)
  simp only [Assembly.Ports.pressure_zero, Assembly.Ports.pressure_one, Assembly.Ports.pressure_two,
    Assembly.Ports.pressure_three] at h₀ h₁ h₂ h₃
  exact Prod.ext h₀ (Assembly.Ports.fin3_ext (by linarith) (by linarith) (by linarith))

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
