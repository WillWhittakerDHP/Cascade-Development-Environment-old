import CascadeMemory.State.Present.Stages
import Mathlib.Tactic.FinCases

/-!
# Four descriptions of a socket over three stages

One socket between two endpoints, over three stages.  At a stage the socket is `absent` (nothing installed), or holds
one of two bodies, `closed` or `opened`.  A **world** is a stage-indexed assignment (`World`).  The questions are
`installed s`, `connects s` and `sameBody s s'` (whether two dated observations concern the same installed body).

**(A) Equipment and mode** (`descA`).  It answers `installed` and `connects` (`A_answers_installed`,
`A_answers_connects`) and does not see a replacement (`replacement_invisible_to_A`).

**(B) The relation in effect** (`flip connects`).  It is a projection of (A) (`B_of_A`) and does not separate closed
from absent (`closed_absent_collapse_B`).  On the worlds with no installed-and-closed stage it determines (A)
(`B_determines_A_of_noClosed`).

**(B⁺) Occupant and mode** (`descRich`).  It determines the world (`rich_injective`).  On the worlds where only body `0`
occurs, (A) determines it (`A_determines_rich_of_oneBody`).

**(C) Record profiles.**  Given records with a satisfaction relation, candidate states are the maximal coherent sets of
records.
* The profile of a world of the family is jointly coherent (`profile_coherent`), and two worlds have one profile exactly
  when no record tells them apart (`profile_eq_iff_agree`).
* Every maximal jointly coherent set is the profile of a world of the family (`maximal_is_profile`); when each record
  has a contrary, every profile is maximal (`profile_maximal_of_negations`).
* Two families can have the same records and the same pairwise incidences and differ in joint coherence
  (`Examples.UnrealizedTriangle.pairwise_same_joint_differs`), and a maximal pairwise coherent set need not be a profile
  (`Examples.UnrealizedTriangle.unrealized_candidate`).
* Profiles are injective on the family iff the records separate its worlds (`profile_injective_iff_separates`).  Records
  that do not name the body leave `sameBody` open (`sameBody_free_beyond_profile`).

**(D) Coordinates, admission, order.**
* The admitted configurations of occupant and mode are not a product (`admitted_not_product`).
* Two families of worlds can have the same configurations at every stage and different answers to `sameBody`
  (`occurrences_do_not_give_sameBody`).
* A sequence that leaves a value and returns to it is monotone for no antisymmetric relation (`no_order_on_states`,
  `cycled_returns`).

**Laws and records.**  "Connected at stages 0 and 2" determines "connected at stage 1" on the family in which the socket
does not change (`constant_by_law_determined`), and leaves it open on the family of all worlds
(`unobserved_between_open`).

**Different changes, the same later observation** (`different_changes_same_later`).  Closing and reopening differs from
no change under (A) and (B), with the same reading at the last stage.  Replacing the body is the same as no change under
(A), and differs from it under (B⁺).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

open Cascade.Answer Cascade.Family

/-- The two bodies that can occupy the socket. -/
abbrev Body := Fin 2

/-- What is at the socket at a stage. -/
inductive Slot where
  | absent
  | closed (b : Body)
  | opened (b : Body)
  deriving DecidableEq

/-- A world: the socket at each of three stages. -/
abbrev World := Fin 3 → Slot

/-- The occupant, if any. -/
def Slot.body : Slot → Option Body
  | Slot.absent => none
  | Slot.closed b => some b
  | Slot.opened b => some b

/-- Whether a link is installed. -/
def Slot.inst : Slot → Bool
  | Slot.absent => false
  | _ => true

/-- Whether the link connects the endpoints. -/
def Slot.conn : Slot → Bool
  | Slot.opened _ => true
  | _ => false

/-- Whether a link is installed at stage `s`. -/
def installed (s : Fin 3) (w : Accounts.World) : Bool := (w s).inst

/-- Whether the endpoints are connected at stage `s`. -/
def connects (s : Fin 3) (w : Accounts.World) : Bool := (w s).conn

/-- Whether a body is installed at `s` and the same one at `s'`. -/
def sameBody (s s' : Fin 3) (w : Accounts.World) : Bool := decide ((w s).body ≠ none ∧ (w s).body = (w s').body)

/-! ## (A), (B), (B⁺) as descriptions -/

/-- (A): what is equipped, and its mode. -/
def descA (w : Accounts.World) : Fin 3 → Bool × Bool := fun s => ((w s).inst, (w s).conn)

/-! (B), the relation in effect, is the question `connects` read as a description:
`flip connects w : Fin 3 → Bool`. -/

/-- (B⁺): the occupant, if any, and its mode. -/
def descRich (w : Accounts.World) : Fin 3 → Option Body × Bool := fun s => ((w s).body, (w s).conn)

theorem A_answers_installed (s : Fin 3) (w : Accounts.World) : installed s w = (descA w s).1 := rfl
theorem A_answers_connects (s : Fin 3) (w : Accounts.World) : connects s w = (descA w s).2 := rfl

theorem B_of_A (w : Accounts.World) : flip connects w = fun s => (descA w s).2 := rfl

theorem rich_injective : Function.Injective descRich := by
  intro w w' h
  funext s
  have hs := congrFun h s
  simp only [descRich, Prod.mk.injEq] at hs
  cases hw : w s <;> cases hw' : w' s <;> simp_all [Slot.body, Slot.conn]

/-- A world whose socket holds body `0`, closed, at every stage. -/
def allClosed : Accounts.World := fun _ => Slot.closed 0

/-- A world with nothing installed. -/
def allAbsent : Accounts.World := fun _ => Slot.absent

theorem closed_absent_collapse_B :
    flip connects allClosed = flip connects allAbsent ∧ installed 0 allClosed ≠ installed 0 allAbsent ∧
      descA allClosed ≠ descA allAbsent :=
  ⟨rfl, by decide, fun h => absurd (congrFun h 0) (by decide)⟩

/-- No stage has a link installed and closed. -/
def NoClosed (w : Accounts.World) : Prop := ∀ s, ∀ b, w s ≠ Slot.closed b

theorem B_determines_A_of_noClosed {w w' : Accounts.World} (hw : NoClosed w) (hw' : NoClosed w')
    (h : flip connects w = flip connects w') :
    descA w = descA w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [flip, connects] at hs
  simp only [descA]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn]

/-- Body `0` open throughout. -/
def kept : Accounts.World := fun _ => Slot.opened 0

/-- Body `0` open at stage `0`; replaced by body `1`, open, from stage `1`. -/
def replaced : Accounts.World := fun s => if s = 0 then Slot.opened 0 else Slot.opened 1

theorem replacement_invisible_to_A :
    descA kept = descA replaced ∧ sameBody 0 2 kept = true ∧ sameBody 0 2 replaced = false ∧
      descRich kept ≠ descRich replaced := by
  refine ⟨?_, by decide, by decide, fun h => absurd (congrFun h 2) (by decide)⟩
  funext s
  fin_cases s <;> rfl

/-- Only body `0` ever occupies the socket. -/
def OneBody (w : Accounts.World) : Prop := ∀ s, (w s).body = none ∨ (w s).body = some 0

theorem A_determines_rich_of_oneBody {w w' : Accounts.World} (hw : OneBody w) (hw' : OneBody w')
    (h : descA w = descA w') :
    descRich w = descRich w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [descA, Prod.mk.injEq] at hs
  simp only [descRich]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn, Slot.body]

/-! ## Laws and records -/

/-- The law that the socket is the same at all three stages. -/
def keptByLaw : Set Accounts.World := {w | w 1 = w 0 ∧ w 2 = w 0}

/-- The record: connected at stage `0` and at stage `2`. -/
def openAtEnds (w : Accounts.World) : Prop := connects 0 w = true ∧ connects 2 w = true

theorem constant_by_law_determined : Field.Determined (restrict keptByLaw openAtEnds) (connects 1) «true» := by
  refine ⟨⟨kept, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro w ⟨⟨h1, -⟩, h0, -⟩
  show (w 1).conn = true
  rw [h1]; exact h0

/-- Open, closed, open. -/
def cycled : Accounts.World := fun s => if s = 1 then Slot.closed 0 else Slot.opened 0

theorem unobserved_between_open :
    Field.Underdetermined (restrict (Set.univ : Set Accounts.World) openAtEnds) (connects 1) :=
  ⟨kept, ⟨trivial, rfl, rfl⟩, cycled, ⟨trivial, by decide, by decide⟩, by decide⟩

theorem different_changes_same_later :
    descA cycled ≠ descA kept ∧ flip connects cycled ≠ flip connects kept ∧ descA cycled 2 = descA kept 2 ∧
      descA replaced = descA kept ∧ descRich replaced 2 ≠ descRich kept 2 :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide), rfl,
    replacement_invisible_to_A.1.symm, by decide⟩

/-! ## (C) States from records and distinctions -/

section Records
variable {W R : Type}

/-- The records a world satisfies. -/
def profile (sem : R → W → Prop) (w : W) : Set R := {r | sem r w}

/-- A set of records is **jointly coherent** on a family when one world of the family satisfies them all. -/
def JointCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∃ w ∈ Γ, ∀ r ∈ S, sem r w

/-- Two records are **distinguished** on a family when no world of it satisfies both. -/
def Dist (sem : R → W → Prop) (Γ : Set W) (r r' : R) : Prop := ¬ ∃ w ∈ Γ, sem r w ∧ sem r' w

/-- A set of records is **pairwise coherent** when no two of its records are distinguished. -/
def PairCoh (sem : R → W → Prop) (Γ : Set W) (S : Set R) : Prop := ∀ r ∈ S, ∀ r' ∈ S, ¬ Dist sem Γ r r'

/-- A **derived candidate state**: a maximal coherent set of records (for either notion of coherence). -/
def Maximal (Coh : Set R → Prop) (S : Set R) : Prop := Coh S ∧ ∀ T, Coh T → S ⊆ T → T = S

theorem profile_coherent (sem : R → W → Prop) {Γ : Set W} {w : W} (hw : w ∈ Γ) :
    JointCoh sem Γ (profile sem w) := ⟨w, hw, fun _ hr => hr⟩

theorem pairCoh_of_jointCoh {sem : R → W → Prop} {Γ : Set W} {S : Set R} (h : JointCoh sem Γ S) :
    PairCoh sem Γ S := by
  obtain ⟨w, hw, hall⟩ := h
  exact fun r hr r' hr' hd => hd ⟨w, hw, hall r hr, hall r' hr'⟩

theorem profile_eq_iff_agree (sem : R → W → Prop) (w w' : W) :
    profile sem w = profile sem w' ↔ ∀ r, sem r w ↔ sem r w' := by
  constructor
  · intro h r
    exact ⟨fun hr => (h ▸ (show r ∈ profile sem w from hr) : r ∈ profile sem w'),
      fun hr => (h.symm ▸ (show r ∈ profile sem w' from hr) : r ∈ profile sem w)⟩
  · intro h
    ext r
    exact h r

theorem profile_maximal_of_negations (sem : R → W → Prop) {Γ : Set W} (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {w : W} (hw : w ∈ Γ) :
    Accounts.Maximal (JointCoh sem Γ) (profile sem w) := by
  refine ⟨profile_coherent sem hw, fun T hT hsub => ?_⟩
  obtain ⟨w', -, hall⟩ := hT
  refine Set.Subset.antisymm (fun r hr => ?_) hsub
  by_contra hnot
  have h1 : sem (neg r) w := (hneg r w).2 hnot
  have h2 : sem (neg r) w' := hall _ (hsub h1)
  exact (hneg r w').1 h2 (hall r hr)

theorem maximal_is_profile (sem : R → W → Prop) {Γ : Set W} {S : Set R} (hS : Accounts.Maximal (JointCoh sem Γ) S) :
    ∃ w ∈ Γ, S = profile sem w := by
  obtain ⟨⟨w, hw, hall⟩, hmax⟩ := hS
  exact ⟨w, hw, (hmax _ (profile_coherent sem hw) fun r hr => hall r hr).symm⟩

theorem profile_injective_iff_separates (sem : R → W → Prop) (Γ : Set W) :
    (∀ w ∈ Γ, ∀ w' ∈ Γ, profile sem w = profile sem w' → w = w') ↔
      ∀ w ∈ Γ, ∀ w' ∈ Γ, w ≠ w' → ∃ r, ¬ (sem r w ↔ sem r w') := by
  constructor
  · intro h w hw w' hw' hne
    by_contra hno
    refine hne (h w hw w' hw' ((profile_eq_iff_agree sem w w').2 fun r => ?_))
    by_contra hr
    exact hno ⟨r, hr⟩
  · intro h w hw w' hw' hp
    by_contra hne
    obtain ⟨r, hr⟩ := h w hw w' hw' hne
    exact hr ((profile_eq_iff_agree sem w w').1 hp r)

end Records

/-- Dated records about the socket that do not name the body: "installed at `s`", "connected at `s`". -/
inductive SocketRec where
  | inst (s : Fin 3)
  | conn (s : Fin 3)

/-- What such a record says of a world. -/
def socketSem : SocketRec → Accounts.World → Prop
  | SocketRec.inst s, w => installed s w = true
  | SocketRec.conn s, w => connects s w = true

theorem sameBody_free_beyond_profile :
    profile socketSem kept = profile socketSem replaced ∧ sameBody 0 2 kept ≠ sameBody 0 2 replaced := by
  refine ⟨(profile_eq_iff_agree socketSem kept replaced).2 fun r => ?_, by decide⟩
  cases r with
  | inst s => fin_cases s <;> exact Iff.rfl
  | conn s => fin_cases s <;> exact Iff.rfl

/-! ### Pairwise and joint coherence -/

namespace Examples.UnrealizedTriangle

/-- Three records. -/
abbrev Rc := Fin 3

/-- Three worlds; world `i` satisfies every record except record `i`. -/
def sem3 : Rc → Fin 3 → Prop := fun r w => r ≠ w

/-- Four worlds: the same three, and one satisfying all three records. -/
def sem4 : Rc → Fin 4 → Prop := fun r w => (r : ℕ) ≠ (w : ℕ)

theorem pairwise_same_joint_differs :
    (∀ r r' : Rc, ¬ Dist sem3 Set.univ r r') ∧ (∀ r r' : Rc, ¬ Dist sem4 Set.univ r r') ∧
      ¬ JointCoh sem3 Set.univ Set.univ ∧ JointCoh sem4 Set.univ Set.univ := by
  refine ⟨fun r r' hd => hd ?_, fun r r' hd => hd ⟨3, trivial, ?_, ?_⟩, ?_, ⟨3, trivial, fun r _ => ?_⟩⟩
  · have key : ∀ r r' : Fin 3, ∃ w : Fin 3, r ≠ w ∧ r' ≠ w := by decide
    obtain ⟨w, h1, h2⟩ := key r r'
    exact ⟨w, trivial, h1, h2⟩
  · show (r : ℕ) ≠ 3; omega
  · show (r' : ℕ) ≠ 3; omega
  · rintro ⟨w, -, hall⟩
    exact hall w trivial rfl
  · show (r : ℕ) ≠ 3; omega

theorem unrealized_candidate :
    Accounts.Maximal (PairCoh sem3 Set.univ) Set.univ ∧ ∀ w : Fin 3, profile sem3 w ≠ Set.univ := by
  refine ⟨⟨fun r _ r' _ => pairwise_same_joint_differs.1 r r', fun T _ hsub => Set.Subset.antisymm
    (fun _ _ => trivial) hsub⟩, fun w h => ?_⟩
  have : w ∈ profile sem3 w := h ▸ trivial
  exact this rfl

end Examples.UnrealizedTriangle

/-! ## (D) Coordinates, admission, order -/

/-- An occupant coordinate and a mode coordinate. -/
abbrev Config := Option Body × Bool

/-- An open mode is admitted only with an occupant. -/
def Admitted (c : Config) : Prop := c.1 = none → c.2 = false

theorem admitted_not_product :
    Admitted (none, false) ∧ Admitted (some 0, true) ∧ ¬ Admitted (none, true) :=
  ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd (h rfl) (by decide)⟩

theorem descRich_admitted (w : Accounts.World) (s : Fin 3) : Admitted (descRich w s) := by
  intro h
  simp only [descRich] at h ⊢
  cases e : w s <;> simp_all [Slot.body, Slot.conn]

/-- Body `1` open at stage `0`; replaced by body `0`, open, from stage `1`. -/
def replacedBack : Accounts.World := fun s => if s = 0 then Slot.opened 1 else Slot.opened 0

/-- Body `1` open throughout. -/
def keptOne : Accounts.World := fun _ => Slot.opened 1

theorem occurrences_do_not_give_sameBody :
    (∀ s, Field ({kept, keptOne} : Set Accounts.World) (fun w => descRich w s) =
        Field ({replaced, replacedBack} : Set Accounts.World) (fun w => descRich w s)) ∧
      Field.Determined ({kept, keptOne} : Set Accounts.World) (sameBody 0 2) true ∧
      Field.Determined ({replaced, replacedBack} : Set Accounts.World) (sameBody 0 2) «false» := by
  refine ⟨fun s => ?_, ⟨⟨kept, Or.inl rfl⟩, ?_⟩, ⟨⟨replaced, Or.inl rfl⟩, ?_⟩⟩
  · ext c
    constructor
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
  · rintro w (rfl | rfl) <;> decide
  · rintro w (rfl | rfl) <;> decide

theorem no_order_on_states {S : Type} (σ : Fin 3 → S) (h02 : σ 0 = σ 2) (h01 : σ 0 ≠ σ 1)
    (le : S → S → Prop) (antisymm : ∀ x y, le x y → le y x → x = y) : ¬ (le (σ 0) (σ 1) ∧ le (σ 1) (σ 2)) := by
  rintro ⟨h1, h2⟩
  exact h01 (antisymm _ _ h1 (h02 ▸ h2))

theorem cycled_returns : cycled 0 = cycled 2 ∧ cycled 0 ≠ cycled 1 := by decide

end Cascade.State.Present.Accounts
