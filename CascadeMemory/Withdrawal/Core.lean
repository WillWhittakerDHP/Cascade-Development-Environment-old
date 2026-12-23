import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

/-!
# Withdrawal · the survival criterion for an upward-closed family

`U` is a family of sets of premises: the sets that suffice for something (to exclude an answer, to warrant a
response, to resolve a demand).  All that is used of `U` is that it is upward closed.  A **ground** is a minimal
member; `Grounds U C` are the grounds inside a stock `C`.  Withdrawing `Y` from `C` leaves `C \ Y`.

No Cascade object appears here.  `Exclusion` and `Resolution` supply the two families this subject is about.
-/

namespace Cascade.Withdrawal

variable {α : Type}

/-- A **ground** of `U`: a member no proper subset of which is a member. -/
def IsGround (U : Set (Set α)) (S : Set α) : Prop := S ∈ U ∧ ∀ T, T ⊂ S → T ∉ U

/-- The grounds of `U` that lie inside the stock `C`. -/
def Grounds (U : Set (Set α)) (C : Set α) : Set (Set α) := {S | S ⊆ C ∧ IsGround U S}

/-- **Minimal-ground completeness** on `C`: every member of `U` inside `C` contains a ground. -/
def MinComplete (U : Set (Set α)) (C : Set α) : Prop := ∀ T ⊆ C, T ∈ U → ∃ S ⊆ T, IsGround U S

/-- Membership in `U` is finitely witnessed. -/
def Compact (U : Set (Set α)) : Prop := ∀ T ∈ U, ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ∈ U

/-! ## What survives needs no hypothesis -/

/-- **The grounds left after a withdrawal are exactly the grounds that avoid it.**  No hypothesis on `U`. -/
theorem grounds_sdiff (U : Set (Set α)) (C Y : Set α) :
    Grounds U (C \ Y) = {S | S ∈ Grounds U C ∧ Disjoint S Y} := by
  ext S
  simp only [Grounds, Set.mem_ofPred_eq, Set.subset_sdiff]
  tauto

/-- The grounds inside a smaller stock are the grounds that lie inside it. -/
theorem grounds_sub (U : Set (Set α)) {C C' : Set α} (h : C' ⊆ C) :
    Grounds U C' = {S | S ∈ Grounds U C ∧ S ⊆ C'} := by
  ext S
  simp only [Grounds, Set.mem_ofPred_eq]
  exact ⟨fun hS => ⟨⟨hS.1.trans h, hS.2⟩, hS.1⟩, fun hS => ⟨hS.2, hS.1.2⟩⟩

/-- The grounds left after a restriction are the grounds that lie inside it. -/
theorem grounds_inter (U : Set (Set α)) (C E : Set α) : Grounds U (C ∩ E) = Grounds U C ∩ {S | S ⊆ E} := by
  ext S
  simp only [Grounds, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff]
  tauto

/-- A ground that avoids the withdrawal keeps membership.  Only upward closure is used. -/
theorem survives_of_ground {U : Set (Set α)} (hU : IsUpperSet U) {C Y S : Set α}
    (hS : S ∈ Grounds U C) (hY : Disjoint S Y) : C \ Y ∈ U :=
  hU (Set.subset_sdiff.2 ⟨hS.1, hY⟩) hS.2.1

/-! ## Whether what survives suffices is minimal-ground completeness -/

/-- **Membership inside a complete stock is containing a ground.** -/
theorem mem_iff_ground_sub {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C)
    {T : Set α} (hT : T ⊆ C) : T ∈ U ↔ ∃ S ∈ Grounds U C, S ⊆ T := by
  constructor
  · intro h
    obtain ⟨S, hST, hS⟩ := hc T hT h
    exact ⟨S, ⟨hST.trans hT, hS⟩, hST⟩
  · rintro ⟨S, hS, hST⟩
    exact hU hST hS.2.1

/-- **The survival criterion.**  On a minimal-ground complete stock, membership survives the withdrawal of
`Y` exactly when some ground avoids `Y`. -/
theorem survives_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∈ U ↔ ∃ S ∈ Grounds U C, Disjoint S Y := by
  rw [mem_iff_ground_sub hU hc Set.sdiff_subset]
  exact ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, (Set.subset_sdiff.1 h).2⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, Set.subset_sdiff.2 ⟨hS.1, h⟩⟩⟩

/-- **The hitting form.**  A withdrawal destroys membership exactly when it meets every ground. -/
theorem dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∉ U ↔ ∀ S ∈ Grounds U C, (S ∩ Y).Nonempty := by
  rw [survives_iff hU hc]
  simp only [not_exists, not_and, Set.not_disjoint_iff_nonempty_inter]

/-- **Completeness is exactly what the criterion asks.**  For an upward-closed family, the survival
criterion holds for every withdrawal from `C` if and only if `C` is minimal-ground complete.  An incomplete stock
need not fail it at each withdrawal: for the infinite sets of naturals and `C` all of them, withdrawing everything
makes both sides false. -/
theorem minComplete_iff_survives {U : Set (Set α)} (hU : IsUpperSet U) (C : Set α) :
    MinComplete U C ↔ ∀ Y, C \ Y ∈ U → ∃ S ∈ Grounds U C, Disjoint S Y := by
  constructor
  · intro hc Y; exact (survives_iff hU hc Y).1
  · intro h T hT hTU
    have e : C \ (C \ T) = T := by rw [Set.sdiff_sdiff_cancel_left hT]
    obtain ⟨S, hS, hd⟩ := h (C \ T) (by rw [e]; exact hTU)
    refine ⟨S, fun x hx => ?_, hS.2⟩
    by_contra hxT
    exact Set.disjoint_left.1 hd hx ⟨hS.1 hx, hxT⟩

/-- **Single withdrawal.**  On a complete stock, the stock with `p` alone removed is not a member exactly
when `p` lies in every ground inside the stock. -/
theorem single_dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (p : α) :
    C \ {p} ∉ U ↔ ∀ S ∈ Grounds U C, p ∈ S := by
  rw [dies_iff hU hc]
  simp only [Set.inter_singleton_nonempty]

/-- Completeness passes to smaller stocks. -/
theorem MinComplete.mono {U : Set (Set α)} {C C' : Set α} (hc : MinComplete U C) (h : C' ⊆ C) :
    MinComplete U C' := fun T hT => hc T (hT.trans h)

/-! ## Stocks with the same future

Restricting a stock to `E` leaves `C ∩ E`; withdrawing `Y` leaves `C \ Y = C ∩ Yᶜ`.  So agreement after every
restriction and agreement after every withdrawal are one relation (`sameFuture_iff_sdiff`), and it does not
matter whether the family or its complement is asked about (`sameFuture_compl`).  Evidence restriction
(`Inquiry.RestrictionFutures`) and premise withdrawal (`Withdrawal.Survival`) are both this relation. -/

/-- `Γ` and `Γ'` have the **same future** for `U`: every restriction leaves both in `U` or both outside. -/
def SameFuture (U : Set (Set α)) (Γ Γ' : Set α) : Prop := ∀ E : Set α, (Γ ∩ E ∈ U ↔ Γ' ∩ E ∈ U)

theorem sameFuture_equivalence (U : Set (Set α)) : Equivalence (SameFuture U) :=
  ⟨fun _ _ => Iff.rfl, fun h E => (h E).symm, fun h h' E => (h E).trans (h' E)⟩

/-- Stocks with the same future agree now. -/
theorem SameFuture.mem_iff {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') : Γ ∈ U ↔ Γ' ∈ U := by
  simpa using h Set.univ

/-- Having the same future is stable under every restriction. -/
theorem SameFuture.inter {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') (E : Set α) :
    SameFuture U (Γ ∩ E) (Γ' ∩ E) := by
  intro F
  simpa only [Set.inter_assoc] using h (E ∩ F)

/-- **Coarsest.**  A relation that preserves membership and is stable under restriction is contained in
`SameFuture U`.  No hypothesis on `U`. -/
theorem le_sameFuture {U : Set (Set α)} {R : Set α → Set α → Prop}
    (ha : ∀ Γ Γ', R Γ Γ' → (Γ ∈ U ↔ Γ' ∈ U))
    (hb : ∀ Γ Γ' E, R Γ Γ' → R (Γ ∩ E) (Γ' ∩ E)) :
    ∀ Γ Γ', R Γ Γ' → SameFuture U Γ Γ' :=
  fun _ _ h E => ha _ _ (hb _ _ E h)

/-- **Restrictions and withdrawals give the same relation.** -/
theorem sameFuture_iff_sdiff {U : Set (Set α)} {Γ Γ' : Set α} :
    SameFuture U Γ Γ' ↔ ∀ Y, (Γ \ Y ∈ U ↔ Γ' \ Y ∈ U) :=
  ⟨fun h Y => by simpa only [Set.sdiff_eq] using h Yᶜ,
    fun h E => by simpa only [Set.sdiff_eq, compl_compl] using h Eᶜ⟩

/-- **A family and its complement have the same futures.** -/
theorem sameFuture_compl {U : Set (Set α)} {Γ Γ' : Set α} : SameFuture Uᶜ Γ Γ' ↔ SameFuture U Γ Γ' :=
  forall_congr' fun _ => not_iff_not

/-- **One direction of a future determines grounds.**  No hypothesis on `U`, not even upward closure. -/
theorem grounds_subset_of_future {U : Set (Set α)} {Γ Γ' : Set α}
    (h : ∀ E, Γ ∩ E ∈ U → Γ' ∩ E ∈ U) : Grounds U Γ ⊆ Grounds U Γ' := by
  rintro S ⟨hSΓ, hS⟩
  have h1 : Γ' ∩ S ∈ U := h S (by rw [Set.inter_eq_right.2 hSΓ]; exact hS.1)
  refine ⟨?_, hS⟩
  by_contra hsub
  exact hS.2 _ ⟨Set.inter_subset_right, fun k => hsub (k.trans Set.inter_subset_left)⟩ h1

/-- Stocks with the same future have the same grounds.  No hypothesis on `U`. -/
theorem SameFuture.grounds_eq {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') :
    Grounds U Γ = Grounds U Γ' :=
  Set.Subset.antisymm (grounds_subset_of_future fun E => (h E).1) (grounds_subset_of_future fun E => (h E).2)

/-- **The one-sided criterion.**  For an upward-closed family and a complete `Γ`, every restriction that
leaves `Γ` a member leaves `Γ'` a member exactly when every ground inside `Γ` lies inside `Γ'`.  Nothing is
asked of `Γ'`. -/
theorem future_le_iff_grounds_subset {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) : (∀ E, Γ ∩ E ∈ U → Γ' ∩ E ∈ U) ↔ Grounds U Γ ⊆ Grounds U Γ' := by
  refine ⟨grounds_subset_of_future, fun h E hE => ?_⟩
  obtain ⟨S, hS, hg⟩ := hc _ Set.inter_subset_left hE
  exact hU (Set.subset_inter (h ⟨hS.trans Set.inter_subset_left, hg⟩).1 (hS.trans Set.inter_subset_right)) hg.1

/-- **Between complete stocks, the same future is the same grounds.** -/
theorem sameFuture_iff_grounds_eq {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) (hc' : MinComplete U Γ') : SameFuture U Γ Γ' ↔ Grounds U Γ = Grounds U Γ' :=
  ⟨SameFuture.grounds_eq, fun h E => ⟨(future_le_iff_grounds_subset hU hc).2 h.subset E,
    (future_le_iff_grounds_subset hU hc').2 h.symm.subset E⟩⟩

/-- **Completeness is determined by the future.**  No hypothesis on `U`. -/
theorem SameFuture.minComplete {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ')
    (hc : MinComplete U Γ) : MinComplete U Γ' := by
  intro T hT hTU
  obtain ⟨S, hS, hg⟩ := hc (Γ ∩ T) Set.inter_subset_left ((h T).2 (by rwa [Set.inter_eq_right.2 hT]))
  exact ⟨S, hS.trans Set.inter_subset_right, hg⟩

/-- **One complete stock.**  A stock has the future of a complete one exactly when it has the same grounds
and is itself complete: once one side is complete, completeness of the other is necessary. -/
theorem sameFuture_iff_of_left_complete {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) : SameFuture U Γ Γ' ↔ Grounds U Γ = Grounds U Γ' ∧ MinComplete U Γ' :=
  ⟨fun h => ⟨h.grounds_eq, h.minComplete hc⟩, fun h => (sameFuture_iff_grounds_eq hU hc h.2).2 h.1⟩

/-- **What completeness is for.**  A stock is complete exactly when, among its parts, the grounds inside
determine the future.  (A particular pair can have the same grounds and the same future with neither side
complete.) -/
theorem minComplete_iff_grounds_determine_future {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} :
    MinComplete U C ↔ ∀ Γ ⊆ C, ∀ Γ' ⊆ C, Grounds U Γ = Grounds U Γ' → SameFuture U Γ Γ' := by
  constructor
  · intro hc Γ h Γ' h'
    exact (sameFuture_iff_grounds_eq hU (hc.mono h) (hc.mono h')).2
  · intro h T hT hTU
    by_contra hn
    push Not at hn
    have hG : Grounds U T = Grounds U ∅ := by
      ext S
      exact ⟨fun hS => absurd hS.2 (hn S hS.1), fun hS => ⟨hS.1.trans (Set.empty_subset _), hS.2⟩⟩
    exact hn ∅ (Set.empty_subset _) ⟨(h T hT ∅ (Set.empty_subset _) hG).mem_iff.1 hTU,
      fun V hV => absurd (Set.empty_subset V) hV.2⟩

/-! ## Where completeness comes from -/

theorem exists_ground_of_finset (U : Set (Set α)) (F : Finset α) (hF : (↑F : Set α) ∈ U) :
    ∃ S ⊆ (↑F : Set α), IsGround U S := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ T, T ⊂ (↑F : Set α) → T ∉ U
    · exact ⟨↑F, subset_rfl, hF, hmin⟩
    · push Not at hmin
      obtain ⟨T, hT, hTU⟩ := hmin
      have hfin : T.Finite := F.finite_toSet.subset hT.subset
      have e : (↑hfin.toFinset : Set α) = T := hfin.coe_toFinset
      obtain ⟨S, hS, hg⟩ := ih hfin.toFinset (by rw [← Finset.coe_ssubset, e]; exact hT) (by rw [e]; exact hTU)
      exact ⟨S, (e ▸ hS).trans hT.subset, hg⟩

/-- **A finite member contains a ground.** -/
theorem exists_ground_of_finite (U : Set (Set α)) {T : Set α} (hfin : T.Finite) (hT : T ∈ U) :
    ∃ S ⊆ T, IsGround U S := by
  have e : (↑hfin.toFinset : Set α) = T := hfin.coe_toFinset
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finset U hfin.toFinset (by rw [e]; exact hT)
  exact ⟨S, e ▸ hS, hg⟩

/-- **Finite stocks are complete.** -/
theorem minComplete_of_finite (U : Set (Set α)) {C : Set α} (hC : C.Finite) : MinComplete U C :=
  fun _ hT hTU => exists_ground_of_finite U (hC.subset hT) hTU

/-- **Compact families are complete on every stock.** -/
theorem minComplete_of_compact {U : Set (Set α)} (hU : Compact U) (C : Set α) : MinComplete U C := by
  intro T _ hTU
  obtain ⟨T₀, hT₀, hfin, hT₀U⟩ := hU T hTU
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finite U hfin hT₀U
  exact ⟨S, hS.trans hT₀, hg⟩

end Cascade.Withdrawal
