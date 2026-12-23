import CascadeMemory.DutyAssignment.Services.DivisionWindowChoice

/-!
# Division into duties each part can discharge

Part `j` reads the window `u j` and controls the coordinates `c j`; the rest of its window is its input.  A sound,
clearing, window-local division into dischargeable duties exists iff each part has a response to every history,
changing only what it controls, such that the canonical duties of the intended histories enlarged by the responses are
sound.  When every input already occurs in an intended history, this is the hull condition of `division`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull WindowChoice

section General

variable {ι J : Type} {X : ι → Type} (u c : J → Set ι)

/-- Whatever the coordinates outside `c j` are, some setting of those in `c j` meets the duty `D j`. -/
def Dischargeable (D : J → Set (∀ i, X i)) : Prop := ∀ j x, ∃ y ∈ D j, AgreeOn (c j)ᶜ y x

theorem controlled_division (Γ W G : Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Dischargeable c D ∧ Clears G D ∧ Sound Γ W D) ↔
      ∃ f : J → (∀ i, X i) → ∀ i, X i, (∀ j x, AgreeOn (c j)ᶜ (f j x) x) ∧
        Γ ∩ ⋂ j, canon u (G ∪ Set.range (f j)) j ⊆ W := by
  constructor
  · rintro ⟨D, hD, hc, hG, hS⟩
    choose f hf hfc using hc
    refine ⟨f, hfc, fun x ⟨hx, h⟩ => hS ⟨hx, Set.mem_iInter.2 fun j => ?_⟩⟩
    obtain ⟨g, hg | ⟨y, rfl⟩, hxg⟩ := Set.mem_iInter.1 h j
    · exact (hD j x g hxg).2 (Set.mem_iInter.1 (hG hg) j)
    · exact (hD j x _ hxg).2 (hf j y)
  · rintro ⟨f, hf, hS⟩
    exact ⟨fun j => canon u (G ∪ Set.range (f j)) j, fun j => windowLocal_canon u _ j,
      fun j x => ⟨f j x, ⟨_, .inr ⟨x, rfl⟩, fun _ _ => rfl⟩, hf j x⟩,
      fun x hx => Set.mem_iInter.2 fun _ => ⟨x, .inl hx, fun _ _ => rfl⟩, hS⟩

theorem dischargeable_canon_iff (G : Set (∀ i, X i)) :
    Dischargeable c (canon u G) ↔ ∀ j x, ∃ g ∈ G, AgreeOn (u j \ c j) x g := by
  classical
  refine forall₂_congr fun j x => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨g, hg, hy⟩, hx⟩
    exact ⟨g, hg, fun i hi => (hx i hi.2).symm.trans (hy i hi.1)⟩
  · rintro ⟨g, hg, hx⟩
    refine ⟨(c j).piecewise g x, ⟨g, hg, fun i hi => ?_⟩, fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi⟩
    by_cases h : i ∈ c j
    · simp [h]
    · simpa [h] using hx i ⟨hi, h⟩

theorem controlled_division_iff_hull {G : Set (∀ i, X i)} (h : ∀ j x, ∃ g ∈ G, AgreeOn (u j \ c j) x g)
    (Γ W : Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Dischargeable c D ∧ Clears G D ∧ Sound Γ W D) ↔ Γ ∩ H u G ⊆ W :=
  ⟨fun ⟨D, hD, _, hG, hS⟩ => (division u Γ W G).1 ⟨D, hD, hG, hS⟩, fun hH =>
    ⟨canon u G, windowLocal_canon u G, (dischargeable_canon_iff u c G).2 h, clears_canon u G,
      by rwa [Sound, iInter_canon]⟩⟩

/-- A window-local duty binds when some setting of the controlled coordinates would breach it; whether it does
depends only on the part's inputs. -/
theorem readsOnly_binds {D : J → Set (∀ i, X i)} (hD : WindowLocal u D) (j : J) :
    ReadsOnly (u j \ c j) fun x => ∃ y ∉ D j, AgreeOn (c j)ᶜ y x := by
  classical
  have key : ∀ x x' : ∀ i, X i, AgreeOn (u j \ c j) x x' → (∃ y ∉ D j, AgreeOn (c j)ᶜ y x) →
      ∃ y ∉ D j, AgreeOn (c j)ᶜ y x' := by
    rintro x x' hx ⟨y, hy, hyx⟩
    refine ⟨(c j).piecewise y x', fun h => hy ((hD j _ _ fun i hi => ?_).2 h),
      fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi⟩
    by_cases h : i ∈ c j
    · simp [h]
    · simpa [h] using (hyx i h).trans (hx i ⟨hi, h⟩)
  exact fun x x' hx => ⟨key x x' hx, key x' x fun i hi => (hx i hi).symm⟩

end General

/-- The controller sets the send, the pump the delivery. -/
def controls : Two → Set Coord
  | .controller => {.s}
  | .pump => {.d}

/-- When the pump also reads the send, its canonical duty cannot be discharged on a lost call.  Asking for
dischargeable duties does not clear the pump: some sound clearing division into them still faults it there. -/
theorem lost_call_controlled :
    ¬ Dischargeable controls (canon winS Division.G) ∧
      ∃ D, WindowLocal winS D ∧ Dischargeable controls D ∧ Clears Division.G D ∧ Sound Set.univ W D ∧
        h3 ∉ D .pump := by
  constructor
  · rw [dischargeable_canon_iff]
    intro h
    obtain ⟨g, rfl | rfl, hg⟩ := h .pump h3
    · simpa [h3, h1] using hg .r (by simp [winS, controls])
    · simpa [h3, h2] using hg .s (by simp [winS, controls])
  · refine ⟨fun | .controller => imp .m .s | .pump => imp .s .d, ?_, ?_, ?_, ?_, by simp [h3, imp]⟩
    · rintro (_ | _) <;> exact readsOnly_imp _ _ _ (by simp [winS]) (by simp [winS])
    · rintro (_ | _) x
      · exact ⟨mk (x .m) true (x .r) (x .d), by simp [imp], by rintro (_ | _ | _ | _) <;> simp [controls]⟩
      · exact ⟨mk (x .m) (x .s) (x .r) true, by simp [imp], by rintro (_ | _ | _ | _) <;> simp [controls]⟩
    · rintro x (rfl | rfl) <;> refine Set.mem_iInter.2 ?_ <;> rintro (_ | _) <;> simp [imp, h1, h2]
    · exact fun x hx hm => (Set.mem_iInter.1 hx.2 .pump) ((Set.mem_iInter.1 hx.2 .controller) hm)

end Cascade.DutyAssignment.Services.Division
