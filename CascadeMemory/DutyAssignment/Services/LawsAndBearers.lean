import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# A law, a further bearer, or one coordinate for two

Demanding nothing is adequate iff the admitted histories already give the service and show every owed circumstance.  A
law that reads one window can be replaced by a further part that has this window and the law as its duty.  So a service
that some history gives in each owed circumstance is always divided by adding a part that reads everything and bears the
whole service: the question of dividing it has content only for given parts and windows.  A law that identifies
coordinates can be replaced by merging them.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division

section General

variable {ι J Cir : Type} {X : ι → Type} {u : J → Set ι} {Γ W : Set (∀ i, X i)} {circ : (∀ i, X i) → Cir}
  {Owed : Set Cir}

theorem adequate_idle_iff : Adequate u Γ W circ Owed (fun _ => Set.univ) ↔ Γ ⊆ W ∧ Owed ⊆ circ '' Γ := by
  simp [Adequate, WindowLocal, ReadsOnly, Sound, Covering, Set.subset_def]

theorem adequate_bearer_iff {w : Set ι} {L : Set (∀ i, X i)} (hL : ReadsOnly w (· ∈ L)) (D : J → Set (∀ i, X i)) :
    Adequate (fun o : Option J => o.elim w u) Γ W circ Owed (fun o => o.elim L D) ↔
      Adequate u (Γ ∩ L) W circ Owed D := by
  have hi : Γ ∩ ⋂ o : Option J, o.elim L D = Γ ∩ L ∩ ⋂ j, D j := by
    ext x; simp [Option.forall, and_assoc]
  rw [Adequate, Adequate, Sound, Sound, Covering, Covering, hi]
  exact and_congr_left' ⟨fun h j => h (some j), fun h => Option.rec hL h⟩

/-- `π` sends each coordinate to the one that replaces it. -/
theorem adequate_merge {κ : Type} {Y : κ → Type} (π : ι → κ) {u : J → Set ι} {Γ W : Set (∀ i, Y (π i))}
    {circ : (∀ i, Y (π i)) → Cir} {D : J → Set (∀ i, Y (π i))}
    (hD : Adequate u (Γ ∩ Set.range fun (y : ∀ k, Y k) i => y (π i)) W circ Owed D) :
    Adequate (fun j => π '' u j) {y : ∀ k, Y k | (fun i => y (π i)) ∈ Γ} {y | (fun i => y (π i)) ∈ W}
      (fun y => circ fun i => y (π i)) Owed (fun j => {y | (fun i => y (π i)) ∈ D j}) := by
  refine ⟨fun j x y h => hD.1 j _ _ fun i hi => h _ ⟨i, hi, rfl⟩, fun y hy => hD.2.1 ⟨⟨hy.1, y, rfl⟩, ?_⟩,
    fun c hc => ?_⟩
  · exact Set.mem_iInter.2 fun j => Set.mem_iInter.1 hy.2 j
  · obtain ⟨_, ⟨⟨hx, y, rfl⟩, hxD⟩, rfl⟩ := hD.2.2 c hc
    exact ⟨y, ⟨hx, Set.mem_iInter.2 fun j => Set.mem_iInter.1 hxD j⟩, rfl⟩

end General

/-- **Who chooses the shared bit owes nothing**: with either value of the bit fixed, `leader` is adequate for
`Exactly`.  What is owed is that both pumps read the same choice. -/
theorem Examples.SharedChoice.adequate_leader_at (k : Bool) :
    Adequate win (ΓLaw ∩ {x | x .kA = k}) Exactly circ TwoPumps.Owed leader := by
  refine ⟨windowLocal_leader, fun x hx => sound_leader ⟨hx.1.1, hx.2⟩, ?_⟩
  rintro ⟨a, b⟩ hc
  refine ⟨mk a b (a && (!b || k)) (b && (!a || !k)) k k, ⟨⟨⟨?_, rfl⟩, rfl⟩, Set.mem_iInter.2 ?_⟩, rfl⟩
  · exact ⟨hc, by simp +contextual, by simp +contextual⟩
  · rintro (_ | _) <;> simp [leader]

/-- **A proxy for the partner's output.**  B reads `none` in place of A's delivery.  The fallback then fails when the
two come apart, and is sound under a law that they agree. -/
theorem Examples.Pumps.fallback_proxy :
    let D : TwoPumps.Pump → Set (Option TwoPumps.Coord → Bool)
      | .A => {x | (fun i => x (some i)) ∈ fallback .A}
      | .B => {x | x (some .dB) = (x (some .rB) && !x none)}
    let Γ : Set (Option TwoPumps.Coord → Bool) := {x | (fun i => x (some i)) ∈ TwoPumps.Γ}
    let W : Set (Option TwoPumps.Coord → Bool) := {x | (fun i => x (some i)) ∈ TwoPumps.Exactly}
    ¬ Sound Γ W D ∧ Sound (Γ ∩ {x | x none = x (some .dA)}) W D := by
  intro D Γ W
  constructor
  · intro h
    have : (fun o => o.elim true (TwoPumps.mk true true false false)) ∈ W :=
      h ⟨by simp [Γ, TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [D, fallback]⟩
    simp [W, TwoPumps.Exactly] at this
  · rintro x ⟨⟨hΓ, hp⟩, hD⟩
    have hx : ∀ j, (fun i => x (some i)) ∈ fallback j := fun j => ?_
    · exact adequate_fallback.2.1 ⟨hΓ, Set.mem_iInter.2 hx⟩
    have := Set.mem_iInter.1 hD j
    cases j
    · exact this
    · simpa [D, fallback, show x none = x (some .dA) from hp] using this

end Cascade.DutyAssignment.Services.Selection
