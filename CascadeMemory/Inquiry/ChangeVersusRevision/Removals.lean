import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency
import CascadeMemory.Organization.Lift.Passage
import CascadeMemory.Organization.Views.GroundsOnOrganization
import CascadeMemory.State.Present.FreeBeyondOrganization

/-!
# What a statement about changed organizations uses

Statements that join a change (`update`, dated histories), an organization and a state, with one of the three replaced
by arbitrary data.

* **The change.**  Every set is an update, so a statement about all updates is a statement about all sets
  (`forall_update_iff`); under a fixed law it is one about all sets of reachable conditions (`forall_update_law_iff`).
  Every set of pairs is a dated history attribution (`forall_dated_iff`).  A question about the later condition is free
  of the organization on the histories exactly when it is on the update (`freeOf_dated_iff`).
* **The organization.**  Operations that act on separate components commute as far as any report can tell
  (`report_comm_of_separate`), whatever the operations; `Organization.Views.ground_not_separate` is a case.  Commuting
  does not suffice (`comm_not_separate`).
* **Passage and change.**  Getting through a middle whole is three updates in turn leaving something
  (`through_iff_update`).
* **The state.**  When the law keeps a map `org` and nothing else, the present determines the effect of a ground about
  the past exactly when the ground is not free beyond `org` (`present_sufficient_iff_not_freeOf`).  The map is
  arbitrary.  For an arrangement of links and the ground "`a` was connected to `b`", that is when the links do not join
  `a` to `b`, or `a = b` (`past_route_sufficient_iff`).
* **All three needed** (`Examples.Spread.identifies`).  A state that spreads along the links identifies which of two
  arrangements is in force, by a dated change.  It does not without the later record, nor under a law that lets the
  state change independently of the arrangement, and the two records read as undated contradict each other.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision.Removals

open Relation (ReflTransGen)
open Cascade.Answer
open Reference.Kinds.DegreesOfFreedom (FreeOf freeOf_iff_not_resolves)
open _root_.Organization.Incidence (exImg)
open Agreement.Rejoining.Reconstruction (E)
open State.Present (Present Equipped effective)

/-! ## The change -/

section Change
variable {W : Type}

theorem forall_update_iff (P : Set W → Prop) : (∀ τ A φ, P (update τ A φ)) ↔ ∀ Γ, P Γ := by
  refine ⟨fun h Γ => ?_, fun h _ _ _ => h _⟩
  have e : update Eq Set.univ Γ = Γ := by
    rw [(update_eq_revise_iff Eq).2 fun _ _ => Iff.rfl]
    exact Set.univ_inter Γ
  exact e ▸ h Eq Set.univ Γ

theorem forall_update_law_iff (τ : W → W → Prop) (P : Set W → Prop) :
    (∀ A φ, P (update τ A φ)) ↔ ∀ B ⊆ exImg τ Set.univ, P B := by
  constructor
  · intro h B hB
    obtain ⟨φ, hφ⟩ := (change_explains_iff τ Set.univ B).2 hB
    exact hφ ▸ h _ _
  · intro h A φ
    exact h _ fun _ ⟨⟨w, _, ht⟩, _⟩ => ⟨w, trivial, ht⟩

theorem forall_dated_iff (P : Set (W × W) → Prop) :
    (∀ τ A φ, P (lawful τ ∩ before A ∩ after φ)) ↔ ∀ H, P H := by
  refine ⟨fun h H => ?_, fun h _ _ _ => h _⟩
  have e : lawful (fun a b => (a, b) ∈ H) ∩ before Set.univ ∩ after Set.univ = H := by
    ext ⟨a, b⟩
    simp [lawful, before, after]
  exact e ▸ h _ _ _

theorem freeOf_image {M M' K L : Type} (f : M → M') (Γ : Set M) (k : M' → K) (l : M' → L) :
    FreeOf (f '' Γ) k l ↔ FreeOf Γ (fun m => k (f m)) (fun m => l (f m)) := by
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, h⟩
    exact ⟨m, hm, m', hm', h⟩
  · rintro ⟨m, hm, m', hm', h⟩
    exact ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, h⟩

theorem freeOf_dated_iff {Org K : Type} (τ : W → W → Prop) (A φ : Set W) (q : W → K) (org : W → Org) :
    FreeOf (lawful τ ∩ before A ∩ after φ) (fun h => q h.2) (fun h => org h.2) ↔ FreeOf (update τ A φ) q org := by
  rw [update_eq_present]
  exact (freeOf_image Prod.snd _ q org).symm

end Change

/-! ## The organization -/

theorem report_comm_of_separate {S X A B : Type*} (r g : S → S) (rep : S → X) (enc : S → A × B) (read : A × B → X)
    (hread : ∀ s, read (enc s) = rep s) (f : A → A) (k : B → B) (hr : ∀ s, enc (r s) = (f (enc s).1, (enc s).2))
    (hg : ∀ s, enc (g s) = ((enc s).1, k (enc s).2)) (s : S) : rep (r (g s)) = rep (g (r s)) := by
  rw [← hread, ← hread, hr, hg, hg, hr]

/-- The statement of `Organization.Views.ground_not_separate`, from `report_comm_of_separate`. -/
example {W ι O : Type} {L : ι → Type} (v : O → ∀ i, W → L i) {o₀ o₁ : O} {Γ φ : Set W}
    (h : E (v o₀) (Γ ∩ φ) ≠ E (v o₁) (Γ ∩ φ)) {A B : Type*} (enc : O × Set W → A × B)
    (read : A × B → ∀ i, Set (L i)) (hread : ∀ s, read (enc s) = E (v s.1) s.2) (f : A → A) (g : B → B)
    (reorganize : ∀ s, enc (o₀, s.2) = (f (enc s).1, (enc s).2)) :
    ¬ ∀ s, enc (o₁, s.2 ∩ φ) = ((enc s).1, g (enc s).2) := fun ground =>
  h (report_comm_of_separate (fun s => (o₀, s.2)) (fun s => (o₁, s.2 ∩ φ)) (fun s => E (v s.1) s.2) enc read hread f g
    reorganize ground (o₀, Γ))

theorem comm_not_separate :
    (∀ s : Bool, (!(!s)) = (!(!s))) ∧ ¬ ∃ (A B : Type) (enc : Bool → A × B) (read : A × B → Bool) (f : A → A)
      (k : B → B), (∀ s, read (enc s) = s) ∧ (∀ s, enc (!s) = (f (enc s).1, (enc s).2)) ∧
        ∀ s, enc (!s) = ((enc s).1, k (enc s).2) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨A, B, enc, read, f, k, hread, hr, hg⟩
  have e : enc (!true) = enc true :=
    Prod.ext ((congrArg Prod.fst (hg true)).trans rfl) ((congrArg Prod.snd (hr true)).trans rfl)
  have := (hread (!true)).symm.trans ((congrArg read e).trans (hread true))
  exact absurd this (by decide)

/-! ## Passage and change -/

theorem through_iff_exImg {A M C : Type} (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop) (X : Set A)
    (Y : Set M) (Z : Set C) :
    Organization.Lift.Passage.Through R P S X Y Z ↔ (exImg S (exImg P (exImg R X ∩ Y) ∩ Y) ∩ Z).Nonempty :=
  ⟨fun ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩ => ⟨z, ⟨y', ⟨⟨y, ⟨⟨x, hx, hr⟩, hy⟩, hp⟩, hy'⟩, hs⟩, hz⟩,
    fun ⟨z, ⟨y', ⟨⟨y, ⟨⟨x, hx, hr⟩, hy⟩, hp⟩, hy'⟩, hs⟩, hz⟩ => ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩⟩

theorem through_iff_update {W : Type} (R P S : W → W → Prop) (X Y Z : Set W) :
    Organization.Lift.Passage.Through R P S X Y Z ↔ (update S (update P (update R X Y) Y) Z).Nonempty :=
  through_iff_exImg R P S X Y Z

/-! ## The state -/

theorem present_sufficient_iff_not_freeOf {W Org : Type} (org : W → Org) (A₀ ψ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful (fun w w' => org w = org w') ∩ before A₀ →
        H' ⊆ lawful (fun w w' => org w = org w') ∩ before A₀ → present H = present H' →
        present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔ ¬ FreeOf A₀ (· ∈ ψ) org := by
  have key := present_sufficient_on_grounds_iff' (fun w w' => org w = org w') A₀ {ψ}
  simp only [Set.mem_singleton_iff, forall_eq] at key
  rw [key, freeOf_iff_not_resolves, not_not]
  exact ⟨fun h w hw v hv e => propext (h v w hw v hv e rfl),
    fun h w' w hw v hv a b => iff_of_eq (h w hw v hv (a.trans b.symm))⟩

theorem past_route_freeOf_iff {N : Type} (L : N → N → Prop) (a b : N) :
    FreeOf {p : Present N | p.org = ⟨L⟩} (· ∈ {p | ReflTransGen (effective p) a b}) (fun p => p.org) ↔
      a ≠ b ∧ ReflTransGen L a b := by
  have up (p : Present N) (hp : p.org = ⟨L⟩) (h : ReflTransGen (effective p) a b) : ReflTransGen L a b :=
    ReflTransGen.mono (r := effective p) (p := L) (fun x y k => by have := k.1; rw [hp] at this; exact this) _ _ h
  constructor
  · rintro ⟨p, hp, p', hp', -, hne⟩
    refine ⟨?_, by_contra fun hL => hne (propext (iff_of_false (fun h => hL (up p hp h)) fun h => hL (up p' hp' h)))⟩
    rintro rfl
    exact hne (propext (iff_of_true ReflTransGen.refl ReflTransGen.refl))
  · rintro ⟨hab, h⟩
    refine ⟨⟨⟨L⟩, fun _ _ => true⟩, rfl, ⟨⟨L⟩, fun _ _ => false⟩, rfl, rfl, fun e => ?_⟩
    have h1 : ReflTransGen (effective (⟨⟨L⟩, fun _ _ => true⟩ : Present N)) a b :=
      ReflTransGen.mono (r := L) (fun _ _ k => ⟨k, rfl⟩) _ _ h
    have h0 : ReflTransGen (effective (⟨⟨L⟩, fun _ _ => false⟩ : Present N)) a b := (iff_of_eq e).1 h1
    rcases ReflTransGen.cases_head h0 with e | ⟨c, hc, -⟩
    · exact hab e
    · exact Bool.noConfusion hc.2

theorem past_route_sufficient_iff {N : Type} (L : N → N → Prop) (a b : N) :
    (∀ H H' : Set (Present N × Present N), H ⊆ lawful (fun w w' => w.org = w'.org) ∩ before {p | p.org = ⟨L⟩} →
        H' ⊆ lawful (fun w w' => w.org = w'.org) ∩ before {p | p.org = ⟨L⟩} → present H = present H' →
        present (H ∩ before {p | ReflTransGen (effective p) a b}) =
          present (H' ∩ before {p | ReflTransGen (effective p) a b})) ↔
      (ReflTransGen L a b → a = b) := by
  rw [present_sufficient_iff_not_freeOf (fun p : Present N => p.org), past_route_freeOf_iff]
  tauto

/-! ## All three needed -/

namespace Examples.Spread

/-- Which link from place `0` is installed (`true`: to `1`, `false`: to `2`), and which places are filled. -/
abbrev Cfg := Bool × (Fin 3 → Bool)

/-- The place the installed link leads to. -/
def target (o : Bool) : Fin 3 := if o then 1 else 2

/-- The arrangement stays, and what is at `0` spreads along the installed link. -/
def spread (w w' : Cfg) : Prop := w' = (w.1, fun n => w.2 n || (w.2 0 && n == target w.1))

/-- The arrangement stays, and the state changes in any way. -/
def anyState (w w' : Cfg) : Prop := w'.1 = w.1

/-- Only place `0` is filled. -/
def onlyZero : Set Cfg := {w | w.2 = fun n => n == 0}

/-- Place `1` is filled. -/
def oneFilled : Set Cfg := {w | w.2 1 = true}

theorem identifies :
    Field.Determined (update spread onlyZero oneFilled) Prod.fst true ∧
      Field.Underdetermined (update spread onlyZero Set.univ) Prod.fst ∧
      Field.Underdetermined (update anyState onlyZero oneFilled) Prod.fst ∧ revise onlyZero oneFilled = ∅ := by
  refine ⟨⟨⟨_, ⟨(true, fun n => n == 0), rfl, rfl⟩, by simp [oneFilled, target]⟩, ?_⟩,
    ⟨_, ⟨⟨(true, fun n => n == 0), rfl, rfl⟩, trivial⟩, _, ⟨⟨(false, fun n => n == 0), rfl, rfl⟩, trivial⟩, by simp⟩,
    ⟨(true, fun _ => true), ⟨⟨(true, fun n => n == 0), rfl, rfl⟩, rfl⟩, (false, fun _ => true),
      ⟨⟨(false, fun n => n == 0), rfl, rfl⟩, rfl⟩, by simp⟩, ?_⟩
  · rintro _ ⟨⟨⟨o, s⟩, hs, rfl⟩, h⟩
    simp only [onlyZero, Set.mem_ofPred_eq] at hs
    subst hs
    cases o
    · simp [oneFilled, target] at h
    · rfl
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨o, s⟩ ⟨hs, h⟩
    simp only [onlyZero, oneFilled, Set.mem_ofPred_eq] at hs h
    subst hs
    simp at h

end Examples.Spread

end Cascade.Inquiry.ChangeVersusRevision.Removals
