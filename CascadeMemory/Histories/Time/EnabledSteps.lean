import CascadeMemory.Histories.Time.Followers

/-!
# When a readout settles whether a step can be taken

Steps `R` between formed values lift along a readout `π` exactly when the readouts that can be reached by one step are
the same from any two formed values with one readout (`stepLifts_iff_reachable_readouts`).  If the readout before a step
determines the one after it, all that is left is whether some step can be taken: the steps lift exactly when `π` settles
that among the formed values (`stepLifts_iff_enabled`).

For a system with a follower that is formed at part of the references only, let the step of the system lift, and let the
readout of the follower after a change be determined by its readout before and the new reference.  Then the joint step
lifts exactly when the two readouts settle whether the follower has, on its bearer, a formed value at each reference
that the system can move to (`stepLifts_followStep_iff_completes`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {V K : Type*} {Φ : V → Prop} {R : V → V → Prop} {π : V → K}

theorem stepLifts_iff_reachable_readouts (hR : ∀ x y, R x y → Φ x ∧ Φ y) :
    StepLifts Φ R π ↔ ∀ x x', Φ x → Φ x' → π x' = π x → {k | ∃ y, R x y ∧ π y = k} = {k | ∃ y, R x' y ∧ π y = k} := by
  constructor
  · intro H
    have key x x' (hx' : Φ x') (e : π x' = π x) : {k | ∃ y, R x y ∧ π y = k} ⊆ {k | ∃ y, R x' y ∧ π y = k} := by
      rintro _ ⟨y, h, rfl⟩
      obtain ⟨y', h1, -, h2⟩ := H h x' hx' e
      exact ⟨y', h1, h2⟩
    exact fun x x' hx hx' e => (key x x' hx' e).antisymm (key x' x hx e.symm)
  · intro H x y h x' hx' e
    obtain ⟨y', h1, h2⟩ := (H x x' (hR x y h).1 hx' e).subset ⟨y, h, rfl⟩
    exact ⟨y', h1, (hR _ _ h1).2, h2⟩

theorem stepLifts_iff_enabled (hR : ∀ x y, R x y → Φ x ∧ Φ y)
    (hπ : ∀ x y x' y', R x y → R x' y' → π x' = π x → π y' = π y) :
    StepLifts Φ R π ↔ ∀ x x', Φ x → Φ x' → π x' = π x → ((∃ y, R x y) ↔ ∃ y, R x' y) := by
  constructor
  · intro H
    have key x x' (hx' : Φ x') (e : π x' = π x) : (∃ y, R x y) → ∃ y, R x' y := fun ⟨_, h⟩ =>
      (H h x' hx' e).imp fun _ h => h.1
    exact fun x x' hx hx' e => ⟨key x x' hx' e, key x' x hx e.symm⟩
  · intro H x y h x' hx' e
    obtain ⟨y', h'⟩ := (H x x' (hR x y h).1 hx' e).1 ⟨y, h⟩
    exact ⟨y', h', (hR _ _ h').2, hπ _ _ _ _ h h' e⟩

theorem stepLifts_followStep_iff_completes {Z B X K' : Type*} {Φ' : Z → Prop} {β : Z → B} {ref : Z → X}
    {out : K → X} {ρ : Z → K'} (H : StepLifts Φ R π)
    (hρ : ∀ z y z' y', Φ' z → Φ' y → Φ' z' → Φ' y' → β y = β z → β y' = β z' → ρ z' = ρ z → ref y' = ref y →
      ρ y' = ρ y) :
    StepLifts (fun x : V × Z => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out (π x.1))
        (followStep R (fun x => out (π x)) Φ' β ref) (Prod.map π ρ) ↔
      ∀ x y z z', Φ x → R x y → Φ' z → Φ' z' → ref z = out (π x) → ref z' = out (π x) → ρ z' = ρ z →
        (∃ w, Φ' w ∧ β w = β z ∧ ref w = out (π y)) → ∃ w, Φ' w ∧ β w = β z' ∧ ref w = out (π y) := by
  constructor
  · rintro L x y z z' hx hR hz hz' hr hr' e ⟨w, hw, hb, hrw⟩
    obtain ⟨⟨y', w'⟩, ⟨-, -, ⟨h1, h2⟩, h3⟩, -, h4⟩ := L (x := (x, z)) (y := (y, w)) ⟨hR, ⟨hz, hr⟩, ⟨hw, hrw⟩, hb⟩
      (x, z') ⟨hx, hz', hr'⟩ (Prod.ext rfl e)
    exact ⟨w', h1, h3, h2.trans (congrArg out (congrArg Prod.fst h4))⟩
  · rintro C ⟨x, z⟩ ⟨y, w⟩ ⟨hR, ⟨hz, hr⟩, ⟨hw, hrw⟩, hb⟩ ⟨x', z'⟩ ⟨hx', hz', hr'⟩ e
    have e₁ : π x' = π x := congrArg Prod.fst e
    obtain ⟨y', h1, h2, h3⟩ := H hR x' hx' e₁
    have h3' : out (π y') = out (π y) := congrArg out h3
    obtain ⟨w', hw', hb', hrw'⟩ := C x' y' z z' hx' h1 hz hz' (hr.trans (congrArg out e₁.symm)) hr'
      (congrArg Prod.snd e) ⟨w, hw, hb, hrw.trans h3'.symm⟩
    exact ⟨(y', w'), ⟨h1, ⟨hz', hr'⟩, ⟨hw', hrw'⟩, hb'⟩, ⟨h2, hw', hrw'⟩,
      Prod.ext h3 (hρ z w z' w' hz hw hz' hw' hb hb' (congrArg Prod.snd e) (hrw'.trans (h3'.trans hrw.symm)))⟩

end Cascade.Histories.Time
