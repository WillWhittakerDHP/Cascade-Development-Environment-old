import CascadeMemory.Form.LeafClaim.IsolatedAdditions

/-!
# Properties of situations no shared-portion formula defines

If a property holds in a situation and fails after adding a portion that `sf_dup` hides from `SF`, no formula of `SF`
defines it over the completions (`not_definable_of_addition`).  Inclusion of one feature in another, and totality of
two features, over the portions of the open holder are not definable for this reason
(`inclusion_totality_not_definable`).  The condition is sufficient only: `noTriple_dominated` and
`noTriple_not_definable` show a property that no dominated addition changes and that is still not definable.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres PortionFormulas PortionFormulas.OneHolder

variable {P : Pres} {G : Comp} {l l' : ℕ}

/-- A copy of a leaf that is not a declared point may be added. -/
theorem dup_completes (hG : P.Completes G) (hl : l ∈ G.leaves) (hl' : l' ∉ G.leaves)
    (hp : ∀ o, G.owner l = some o → P.isPoint o = false) : P.Completes (dupC G l l') := by
  have ne : ∀ b ∈ G.leaves, b ≠ l' := fun b hb e => hl' (e ▸ hb)
  have ow : ∀ b ∈ G.leaves, (dupC G l l').owner b = G.owner b := fun b hb => if_neg (ne b hb)
  refine ⟨fun e he => (hG.edges e he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _), fun a ha o ho => ?_,
    fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · have ho : G.owner l = some o := by simpa [dupC] using ho
      exact ⟨(hG.own l hl o ho).1, fun h => by simp [hp o ho] at h⟩
    · exact hG.own a ha o (ow a ha ▸ ho)
  · obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
    exact ⟨a, List.mem_cons_of_mem _ ha, (dup_den_old (ne a ha)).2 hd⟩
  · rw [ow _ (hG.edges e he).1, ow _ (hG.edges e he).2]; exact hG.lic e he
  · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
    exact ⟨f, hf, (dup_den_old (ne _ (hG.edges f hf).1)).2 h1, (dup_den_old (ne _ (hG.edges f hf).2)).2 h2⟩

/-- In particular when every feature of the added leaf is one of `l`: then `c = l` serves all pairs. -/
theorem not_definable_of_addition {w w' : LVal} {R : Comp → LVal → Prop} (hG : P.Completes G) (hl : l ∈ G.leaves)
    (hl' : l' ∉ G.leaves) (hp : ∀ o, G.owner l = some o → P.isPoint o = false)
    (old : ∀ a, ∀ b ∈ G.leaves, w' a b = w a b)
    (pairs : ∀ a b, w' a l' = true → w' b l' = true →
      ∃ c ∈ G.leaves, G.owner c = G.owner l ∧ w a c = true ∧ w b c = true)
    (h : R G w) (h' : ¬ R (dupC G l l') w') :
    ¬ ∃ χ : SF, ∀ G w, P.Completes G → (χ.holds P G w ↔ R G w) := fun ⟨χ, H⟩ =>
  h' ((H _ _ (dup_completes hG hl hl' hp)).1 ((sf_dup hG.edges hl hl' old pairs χ).2 ((H _ _ hG).2 h)))

theorem inclusion_totality_not_definable {a b : ℕ} (hab : a ≠ b) :
    (¬ ∃ χ : SF, ∀ G w, OneHolder.P.Completes G →
      (χ.holds OneHolder.P G w ↔ (QF.alls 2 (.or (.not (.feat a)) (.feat b))).holds OneHolder.P G w)) ∧
    ¬ ∃ χ : SF, ∀ G w, OneHolder.P.Completes G →
      (χ.holds OneHolder.P G w ↔ (QF.alls 2 (.or (.feat a) (.feat b))).holds OneHolder.P G w) := by
  have key : ∀ (θ : LF) (s : ℕ → Bool), (θ.holds OneHolder.P Gr (fun _ _ => true) 100) →
      (¬ θ.holds OneHolder.P (dupC Gr 100 101) (fun c l => l == 100 || s c) 101) →
      ¬ ∃ χ : SF, ∀ G w, OneHolder.P.Completes G →
        (χ.holds OneHolder.P G w ↔ (QF.alls 2 θ).holds OneHolder.P G w) := fun θ s h h' =>
    not_definable_of_addition (R := fun G w => (QF.alls 2 θ).holds OneHolder.P G w) (l := 100) (l' := 101)
      (w := fun _ _ => true) (w' := fun c l => l == 100 || s c) Gr_completes
      (by decide) (by decide) (fun o ho => by obtain rfl : 2 = o := by simpa [Gr] using ho
                                              decide) (by simp [Gr])
      (fun _ _ _ _ => ⟨100, by decide, rfl, rfl, rfl⟩)
      (fun l hl _ => by obtain rfl : l = 100 := by simpa [Gr] using hl
                        exact h)
      fun H => h' (H 101 (by decide) ⟨2, rfl, OneHolder.P.self_mem_ups _⟩)
  exact ⟨key _ (· == a) (by simp [LF.holds]) (by simp [LF.holds, hab.symm]),
    key _ (fun _ => false) (by simp [LF.holds]) (by simp [LF.holds])⟩

end Cascade.Form.LeafClaim.FlagTranslation
