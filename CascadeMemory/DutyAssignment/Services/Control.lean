import CascadeMemory.DutyAssignment.Services.DivisionWindowChoice

/-!
# Division into duties each part can discharge

Part `j` reads the window `u j` and controls the coordinates `c j`; the rest of its window is its input.  A sound,
clearing, window-local division into dischargeable duties exists iff each part has an admitted response to every
admitted history, changing only what it controls, such that the canonical duties of the intended histories enlarged by
the responses are sound.  When every admitted input already occurs in an intended history whose outputs are open to the
part there, this is the hull condition of `division`; in general the hull condition is necessary and not sufficient
(`hull_not_controlled`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull WindowChoice

section General

variable {ι J : Type} {X : ι → Type} (u c : J → Set ι)

/-- Whatever the coordinates outside `c j` are in an admitted history, some admitted setting of those in `c j` meets the
duty `D j`.  What a part controls is supplied, as its window is: neither this nor the existence of a division designates
who has a duty.  When every setting is admitted, a part can follow a duty that is dischargeable and reads only its
decision window: its outputs and what it has read before acting (`SequencedDuties.lean`).  When `Γ` is smaller, the
admitted response may depend on coordinates the part has not read. -/
def Dischargeable (Γ : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop :=
  ∀ j, ∀ x ∈ Γ, ∃ y ∈ Γ ∩ D j, AgreeOn (c j)ᶜ y x

theorem controlled_division (Γ W G : Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Dischargeable c Γ D ∧ Clears G D ∧ Sound Γ W D) ↔
      ∃ f : J → (∀ i, X i) → ∀ i, X i, (∀ j, ∀ x ∈ Γ, f j x ∈ Γ ∧ AgreeOn (c j)ᶜ (f j x) x) ∧
        Γ ∩ ⋂ j, canon u (G ∪ f j '' Γ) j ⊆ W := by
  constructor
  · rintro ⟨D, hD, hc, hG, hS⟩
    choose! f hf hfc using hc
    refine ⟨f, fun j x hx => ⟨(hf j x hx).1, hfc j x hx⟩, fun x ⟨hx, h⟩ => hS ⟨hx, Set.mem_iInter.2 fun j => ?_⟩⟩
    obtain ⟨g, hg | ⟨y, hy, rfl⟩, hxg⟩ := Set.mem_iInter.1 h j
    · exact (hD j x g hxg).2 (Set.mem_iInter.1 (hG hg) j)
    · exact (hD j x _ hxg).2 (hf j y hy).2
  · rintro ⟨f, hf, hS⟩
    exact ⟨fun j => canon u (G ∪ f j '' Γ) j, fun j => windowLocal_canon u _ j,
      fun j x hx => ⟨f j x, ⟨(hf j x hx).1, _, .inr ⟨x, hx, rfl⟩, fun _ _ => rfl⟩, (hf j x hx).2⟩,
      fun x hx => Set.mem_iInter.2 fun _ => ⟨x, .inl hx, fun _ _ => rfl⟩, hS⟩

/-- `hΓ` says that the outputs a part has in a history of `G` are open to it wherever its inputs are the same. -/
theorem dischargeable_canon_iff {Γ G : Set (∀ i, X i)}
    (hΓ : ∀ j, ∀ x ∈ Γ, ∀ g ∈ G, ∀ y, AgreeOn (c j)ᶜ y x → AgreeOn (u j) y g → y ∈ Γ) :
    Dischargeable c Γ (canon u G) ↔ ∀ j, ∀ x ∈ Γ, ∃ g ∈ G, AgreeOn (u j \ c j) x g := by
  classical
  refine forall₃_congr fun j x hx => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨-, g, hg, hy⟩, hx⟩
    exact ⟨g, hg, fun i hi => (hx i hi.2).symm.trans (hy i hi.1)⟩
  · rintro ⟨g, hg, h⟩
    have h1 : AgreeOn (c j)ᶜ ((c j).piecewise g x) x := fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi
    have h2 : AgreeOn (u j) ((c j).piecewise g x) g := fun i hi => by
      by_cases hc : i ∈ c j
      · simp [hc]
      · simpa [hc] using h i ⟨hi, hc⟩
    exact ⟨_, ⟨hΓ j x hx g hg _ h1 h2, g, hg, h2⟩, h1⟩

theorem controlled_division_iff_hull {Γ G : Set (∀ i, X i)} (h : Dischargeable c Γ (canon u G)) (W : Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Dischargeable c Γ D ∧ Clears G D ∧ Sound Γ W D) ↔ Γ ∩ H u G ⊆ W :=
  ⟨fun ⟨D, hD, _, hG, hS⟩ => (division u Γ W G).1 ⟨D, hD, hG, hS⟩, fun hH =>
    ⟨canon u G, windowLocal_canon u G, h, clears_canon u G, by rwa [Sound, iInter_canon]⟩⟩

/-- One part reads a Boolean and controls nothing.  The hull condition of `division` holds, so the service divides, but
into no dischargeable duties: a duty met whatever the inputs, with nothing to set, is no demand. -/
theorem hull_not_controlled :
    let G : Set (Unit → Bool) := {fun _ => false}
    Set.univ ∩ H (fun _ : Unit => Set.univ) G ⊆ G ∧
      ¬ ∃ D, WindowLocal (fun _ : Unit => Set.univ) D ∧ Dischargeable (fun _ => ∅) Set.univ D ∧ Clears G D ∧
        Sound Set.univ G D := by
  refine ⟨fun x hx => ?_, fun ⟨D, _, hc, _, hS⟩ => ?_⟩
  · obtain ⟨g, rfl, hg⟩ := hx.2 ()
    exact funext fun i => hg i trivial
  · have h : (fun _ => true) ∈ ⋂ j, D j := Set.mem_iInter.2 fun j => by
      obtain ⟨y, ⟨-, hy⟩, hyx⟩ := hc j (fun _ => true) trivial
      exact (funext fun i => hyx i (by simp)) ▸ hy
    simpa using congrFun (hS ⟨trivial, h⟩) ()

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
dischargeable duties does not clear the pump: every sound clearing division faults it there, and some are
dischargeable. -/
theorem lost_call_controlled :
    ¬ Dischargeable controls Set.univ (canon winS Division.G) ∧
      (∃ D, WindowLocal winS D ∧ Dischargeable controls Set.univ D ∧ Clears Division.G D ∧ Sound Set.univ W D) ∧
      ∀ D, WindowLocal winS D → Clears Division.G D → Sound Set.univ W D → h3 ∉ D .pump := by
  refine ⟨?_, ?_, fun D hD hG hS hp => h3_not_W (hS ⟨trivial, Set.mem_iInter.2 fun
    | .pump => hp
    | .controller => (hD .controller h3 h1 ?_).2 (Set.mem_iInter.1 (hG (.inl rfl)) .controller)⟩)⟩
  · rw [dischargeable_canon_iff _ _ fun _ _ _ _ _ _ _ _ => trivial]
    intro h
    obtain ⟨g, rfl | rfl, hg⟩ := h .pump h3 trivial
    · simpa [h3, h1] using hg .r (by simp [winS, controls])
    · simpa [h3, h2] using hg .s (by simp [winS, controls])
  · refine ⟨fun | .controller => imp .m .s | .pump => imp .s .d, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> exact readsOnly_imp _ _ _ (by simp [winS]) (by simp [winS])
    · rintro (_ | _) x -
      · exact ⟨mk (x .m) true (x .r) (x .d), by simp [imp], by rintro (_ | _ | _ | _) <;> simp [controls]⟩
      · exact ⟨mk (x .m) (x .s) (x .r) true, by simp [imp], by rintro (_ | _ | _ | _) <;> simp [controls]⟩
    · rintro x (rfl | rfl) <;> refine Set.mem_iInter.2 ?_ <;> rintro (_ | _) <;> simp [imp, h1, h2]
    · exact fun x hx hm => (Set.mem_iInter.1 hx.2 .pump) ((Set.mem_iInter.1 hx.2 .controller) hm)
  · intro i hi
    simp only [winS, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

end Cascade.DutyAssignment.Services.Division
