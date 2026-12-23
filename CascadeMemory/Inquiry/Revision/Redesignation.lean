import Mathlib

/-!
# Re-designating a report to another bearer

Two bearers `v1`, `v2` have a joint history `Bearer → α`, and each report constrains the
trajectory of the bearer that the attribution `att : R → Bearer` assigns it.  The joint family keeps the admissible
joint histories that satisfy every kept report.  Re-designating report `r0` to `v2` is `Function.update att r0 .v2`;
deleting it is keeping only `r ≠ r0`.  For any law, the family after re-designation lies inside the family after
deletion (`redesignate_sub_delete`).

* When the law is a product of a law for each bearer, re-designating `r0` to `v2` leaves `v1` with exactly the
  warrants and possibilities that deleting `r0` leaves, provided that `v2` can satisfy its law, its own reports and
  `r0` (`redesignate_eq_delete_of_product`).  If it cannot, nothing about `v1` is warranted or possible
  (`redesignate_warrant_iff`, `redesignate_possible_iff`).
* Under a law that links the bearers, re-designation can preserve a warrant for `v1` that deletion removes
  (`a2_redesignated_preserves`, `a2_delete_removes`).
* Without a linking law, it can remove a warrant for `v1` and add one for `v2` (`a3_before`, `a3_after`).
-/

namespace Cascade.Inquiry.Revision.Redesignation

inductive Bearer
  | v1
  | v2
  deriving DecidableEq, Repr

section General

variable {α R : Type*}

/-- The joint family: admissible joint histories satisfying every kept report, each report read
on the bearer the attribution assigns it. -/
def Fam (Adm : (Bearer → α) → Prop) (content : R → α → Prop) (att : R → Bearer)
    (keep : R → Prop) (h : Bearer → α) : Prop :=
  Adm h ∧ ∀ r, keep r → content r (h (att r))

/-- `Q` about bearer `b` is warranted: the family is nonempty and every member satisfies it. -/
def Warranted (F : (Bearer → α) → Prop) (b : Bearer) (Q : α → Prop) : Prop :=
  (∃ h, F h) ∧ ∀ h, F h → Q (h b)

/-- `Q` about bearer `b` is possible: some member satisfies it. -/
def Possible (F : (Bearer → α) → Prop) (b : Bearer) (Q : α → Prop) : Prop :=
  ∃ h, F h ∧ Q (h b)

/-- The law is a product of per-valve laws (independent bearers). -/
def ProductLaw (Adm : (Bearer → α) → Prop) (L1 L2 : α → Prop) : Prop :=
  ∀ h, Adm h ↔ L1 (h .v1) ∧ L2 (h .v2)

/-- Keep every report. -/
def everyReport : R → Prop := fun _ => True

/-- Keep every report but `r0` (deletion of `r0`). -/
def allBut (r0 : R) : R → Prop := fun r => r ≠ r0

/-- The joint history with trajectory `x` for `v1` and `y` for `v2`. -/
def glue (x y : α) : Bearer → α
  | .v1 => x
  | .v2 => y

/-- The receiving bearer `v2` stays consistent after receiving `r0`: some `v2`-trajectory obeys
`v2`'s law, `r0`, and every report already attributed to `v2`. -/
def ReceiverConsistent (L2 : α → Prop) (content : R → α → Prop) (att : R → Bearer) (r0 : R) :
    Prop :=
  ∃ y, L2 y ∧ content r0 y ∧ ∀ r, att r = .v2 → content r y

variable [DecidableEq R]

theorem redesignate_sub_delete (Adm : (Bearer → α) → Prop) (content : R → α → Prop)
    (att : R → Bearer) (r0 : R) (b : Bearer) (h : Bearer → α)
    (hh : Fam Adm content (Function.update att r0 b) everyReport h) :
    Fam Adm content att (allBut r0) h := by
  obtain ⟨hA, hc⟩ := hh
  refine ⟨hA, fun r hr => ?_⟩
  have := hc r trivial
  rwa [Function.update_of_ne hr] at this

theorem delete_sub_redesignate_v1 {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) {content : R → α → Prop} {att : R → Bearer} {r0 : R}
    (hrecv : ReceiverConsistent L2 content att r0) (h : Bearer → α)
    (hh : Fam Adm content att (allBut r0) h) :
    ∃ h', Fam Adm content (Function.update att r0 .v2) everyReport h' ∧ h' .v1 = h .v1 := by
  obtain ⟨y, hy2, hy0, hyr⟩ := hrecv
  obtain ⟨hA, hc⟩ := hh
  refine ⟨glue (h .v1) y, ⟨(hP _).2 ⟨((hP h).1 hA).1, hy2⟩, fun r _ => ?_⟩, rfl⟩
  by_cases hr : r = r0
  · subst hr
    simpa [glue] using hy0
  · rw [Function.update_of_ne hr]
    cases hb : att r with
    | v1 =>
      have := hc r hr
      rw [hb] at this
      exact this
    | v2 => exact hyr r hb

theorem receiverConsistent_of_redesignate {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) {content : R → α → Prop} {att : R → Bearer} {r0 : R}
    (h : Bearer → α) (hh : Fam Adm content (Function.update att r0 .v2) everyReport h) :
    ReceiverConsistent L2 content att r0 := by
  obtain ⟨hA, hc⟩ := hh
  refine ⟨h .v2, ((hP h).1 hA).2, ?_, fun r hr => ?_⟩
  · simpa using hc r0 trivial
  · have := hc r trivial
    by_cases e : r = r0
    · subst e
      simpa using this
    · rwa [Function.update_of_ne e, hr] at this

theorem redesignate_warrant_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Warranted (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Warranted (Fam Adm content att (allBut r0)) .v1 Q := by
  constructor
  · rintro ⟨⟨h, hh⟩, hall⟩
    have hrecv := receiverConsistent_of_redesignate hP h hh
    refine ⟨hrecv, ⟨h, redesignate_sub_delete _ _ _ _ _ _ hh⟩, fun h' hh' => ?_⟩
    obtain ⟨h'', hh'', he⟩ := delete_sub_redesignate_v1 hP hrecv h' hh'
    rw [← he]
    exact hall h'' hh''
  · rintro ⟨hrecv, ⟨h, hh⟩, hall⟩
    obtain ⟨h'', hh'', _⟩ := delete_sub_redesignate_v1 hP hrecv h hh
    exact ⟨⟨h'', hh''⟩, fun h' hh' => hall h' (redesignate_sub_delete _ _ _ _ _ _ hh')⟩

theorem redesignate_possible_iff {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (Q : α → Prop) :
    Possible (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      ReceiverConsistent L2 content att r0 ∧ Possible (Fam Adm content att (allBut r0)) .v1 Q := by
  constructor
  · rintro ⟨h, hh, hq⟩
    exact ⟨receiverConsistent_of_redesignate hP h hh, h, redesignate_sub_delete _ _ _ _ _ _ hh, hq⟩
  · rintro ⟨hrecv, h, hh, hq⟩
    obtain ⟨h'', hh'', he⟩ := delete_sub_redesignate_v1 hP hrecv h hh
    exact ⟨h'', hh'', by rw [he]; exact hq⟩

theorem redesignate_eq_delete_of_product {Adm : (Bearer → α) → Prop} {L1 L2 : α → Prop}
    (hP : ProductLaw Adm L1 L2) (content : R → α → Prop) (att : R → Bearer) (r0 : R)
    (hrecv : ReceiverConsistent L2 content att r0) (Q : α → Prop) :
    (Warranted (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      Warranted (Fam Adm content att (allBut r0)) .v1 Q) ∧
    (Possible (Fam Adm content (Function.update att r0 .v2) everyReport) .v1 Q ↔
      Possible (Fam Adm content att (allBut r0)) .v1 Q) :=
  ⟨(redesignate_warrant_iff hP content att r0 Q).trans (and_iff_right hrecv),
   (redesignate_possible_iff hP content att r0 Q).trans (and_iff_right hrecv)⟩

end General

/-! ### Concrete valves: positions at occasions 0, 1, 2 (`true` = open) -/

abbrev Traj := Fin 3 → Bool

/-- The return: same position at occasions 0 and 2. -/
def Ret (x : Traj) : Prop := x 0 = x 2

/-! #### A law linking the bearers -/

/-- Two reports: "closed at 0" and "closed at 2". -/
inductive RepA
  | closed0
  | closed2
  deriving DecidableEq

def contentA : RepA → Traj → Prop
  | .closed0, x => x 0 = false
  | .closed2, x => x 2 = false

/-- Both readings attributed to `v1`. -/
def attA : RepA → Bearer := fun _ => .v1

/-- Both valves on one line: whenever `v1` is open, `v2` is open (so `v2` closed forces `v1`
closed). -/
def Linked (h : Bearer → Traj) : Prop := ∀ t, h .v1 t = true → h .v2 t = true

theorem linked_allClosed : Linked (glue (fun _ => false) (fun _ => false)) := by
  intro t h
  simp [glue] at h

theorem linked_not_product : ¬ ∃ L1 L2 : Traj → Prop, ProductLaw Linked L1 L2 := by
  rintro ⟨L1, L2, hP⟩
  have h1 := (hP (glue (fun _ => true) (fun _ => true))).1 (fun _ _ => rfl)
  have h2 := (hP (glue (fun _ => false) (fun _ => false))).1 linked_allClosed
  have h3 := (hP (glue (fun _ => true) (fun _ => false))).2 ⟨h1.1, h2.2⟩
  exact absurd (h3 0 rfl) (by simp [glue])

theorem a2_before : Warranted (Fam Linked contentA attA everyReport) .v1 Ret := by
  refine ⟨⟨glue (fun _ => false) (fun _ => false), linked_allClosed,
    fun r _ => by cases r <;> rfl⟩, ?_⟩
  rintro h ⟨_, hc⟩
  have c0 : h .v1 0 = «false» := hc .closed0 trivial
  have c2 : h .v1 2 = «false» := hc .closed2 trivial
  show h .v1 0 = h .v1 2
  rw [c0, c2]

theorem a2_redesignated_preserves :
    Warranted (Fam Linked contentA (Function.update attA .closed2 .v2) everyReport) .v1 Ret := by
  refine ⟨⟨glue (fun _ => false) (fun _ => false), linked_allClosed,
    fun r _ => by cases r <;> simp [glue, contentA, attA]⟩, ?_⟩
  rintro h ⟨hL, hc⟩
  have c0 := hc .closed0 trivial
  have c2 := hc .closed2 trivial
  simp [contentA, attA] at c0 c2
  show h .v1 0 = h .v1 2
  rw [c0]
  cases hx : h .v1 2
  · rfl
  · have := hL 2 hx
    rw [c2] at this
    cases this

theorem a2_delete_removes :
    ¬ Warranted (Fam Linked contentA attA (allBut .closed2)) .v1 Ret ∧
      Possible (Fam Linked contentA attA (allBut .closed2)) .v1 Ret := by
  refine ⟨fun ⟨_, hall⟩ => ?_, ⟨glue (fun _ => false) (fun _ => false),
    ⟨linked_allClosed, fun r _ => by cases r <;> rfl⟩, rfl⟩⟩
  have := hall (glue ![false, false, true] (fun _ => true))
    ⟨fun _ _ => rfl, fun r hr => by
      cases r
      · rfl
      · exact absurd rfl hr⟩
  simp [Ret, glue] at this

/-! #### Independent bearers: removal for `v1`, addition for `v2` -/

/-- Reports: `v1` closed at 0, closed at 2, and `v2` closed at 0. -/
inductive RepB
  | c0v1
  | c2
  | c0v2
  deriving DecidableEq

def contentB : RepB → Traj → Prop
  | .c0v1, x => x 0 = false
  | .c2, x => x 2 = false
  | .c0v2, x => x 0 = false

def attB : RepB → Bearer
  | .c0v1 => .v1
  | .c2 => .v1
  | .c0v2 => .v2

/-- No law linking the valves. -/
def Free : (Bearer → Traj) → Prop := fun _ => True

theorem free_product : ProductLaw Free (fun _ => True) (fun _ => True) := fun _ => by
  simp [Free]

theorem a3_before :
    Warranted (Fam Free contentB attB everyReport) .v1 Ret ∧
      ¬ Warranted (Fam Free contentB attB everyReport) .v2 Ret := by
  refine ⟨⟨⟨glue (fun _ => false) (fun _ => false), trivial, fun r _ => by cases r <;> rfl⟩, ?_⟩,
    fun ⟨_, hall⟩ => ?_⟩
  · rintro h ⟨_, hc⟩
    have c0 : h .v1 0 = «false» := hc .c0v1 trivial
    have c2 : h .v1 2 = «false» := hc .c2 trivial
    show h .v1 0 = h .v1 2
    rw [c0, c2]
  · have := hall (glue (fun _ => false) ![false, false, true])
      ⟨trivial, fun r _ => by cases r <;> rfl⟩
    simp [Ret, glue] at this

theorem a3_after :
    ¬ Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ∧
      Possible (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ∧
      Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v2 Ret := by
  have mem0 : Fam Free contentB (Function.update attB .c2 .v2) everyReport
      (glue (fun _ => false) (fun _ => false)) :=
    ⟨trivial, fun r _ => by cases r <;> simp [glue, contentB, attB]⟩
  refine ⟨fun ⟨_, hall⟩ => ?_, ⟨_, mem0, rfl⟩, ⟨_, mem0⟩, ?_⟩
  · have := hall (glue ![false, false, true] (fun _ => false))
      ⟨trivial, fun r _ => by cases r <;> simp [glue, contentB, attB]⟩
    simp [Ret, glue] at this
  · rintro h ⟨_, hc⟩
    have c0 := hc .c0v2 trivial
    have c2 := hc .c2 trivial
    simp [contentB, attB] at c0 c2
    show h .v2 0 = h .v2 2
    rw [c0, c2]

theorem a3_v1_is_deletion :
    (Warranted (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ↔
      Warranted (Fam Free contentB attB (allBut .c2)) .v1 Ret) ∧
    (Possible (Fam Free contentB (Function.update attB .c2 .v2) everyReport) .v1 Ret ↔
      Possible (Fam Free contentB attB (allBut .c2)) .v1 Ret) :=
  redesignate_eq_delete_of_product free_product contentB attB .c2
    ⟨fun _ => false, trivial, rfl, fun r _ => by cases r <;> rfl⟩ Ret

end Cascade.Inquiry.Revision.Redesignation
