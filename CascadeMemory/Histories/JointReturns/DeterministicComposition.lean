import Mathlib

/-!
# Synchronous composition of deterministic systems

For deterministic labelled transition systems composed synchronously and without time over alphabets `A` and `B`, the
joint present at a prefix of a joint word is the pair of the components' presents on the projections
(`jointPresent_eq_sync`).  A joint return gives two distinct ordered cuts of the component runs, each fitting on the
common labels, at which both presents coincide (`cuts_of_jointReturns`).  With disjoint alphabets, runs over their own
alphabets of which the first returns have a joint word along which the joint present returns
(`jointReturns_of_disjoint`).  If a renaming of labels carries the transitions of one system along a run to those of
another, and its initial present to the same, the presents along the run are unchanged (`present_map`).

In the example each component returns along its own run (`S_returns`, `T_returns_shared`), while the joint words for the
two runs, of which there are some (`shared_joint_word`), have no joint return (`shared_no_joint_return`).  Renaming the
shared letter in the second run to a private one leaves the presents of that run as they were (`present_private`), and
then there is a joint return (`private_joint_returns`).  Without the clause that a joint word uses only letters of the
two alphabets, a letter of neither gives a joint return; and the run with the shared letter is the projection of no
word once that letter is outside the second alphabet (`shared_word_limits`).
-/

namespace Cascade.Histories.JointReturns.DeterministicComposition

section Sync

variable {L σ τ : Type*}

/-- A deterministic labelled transition system (partial transition function). -/
structure DLTS (σ L : Type*) where
  init : σ
  δ : σ → L → Option σ

def DLTS.exec (S : DLTS σ L) : σ → List L → Option σ
  | s, [] => some s
  | s, l :: w => (S.δ s l).bind fun s' => S.exec s' w

/-- Projection of a word onto an alphabet. -/
def proj (A : L → Bool) (w : List L) : List L := w.filter A

/-- The component's present after the first `k` labels of its run `u`. -/
def present (S : DLTS σ L) (u : List L) (k : ℕ) : Option σ := S.exec S.init (u.take k)

/-- The component revisits a present along its run `u`. -/
def CompReturns (S : DLTS σ L) (u : List L) : Prop :=
  ∃ a1 a2, a1 < a2 ∧ a2 ≤ u.length ∧ (present S u a1).isSome ∧ present S u a1 = present S u a2

/-- Untimed synchronous composition over alphabets `A`, `B`: a label in both moves both, a label
in one moves that one, a label in neither is refused. -/
def sync (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) : DLTS (σ × τ) L where
  init := (S.init, T.init)
  δ := fun st l =>
    match A l, B l with
    | true, true => (S.δ st.1 l).bind fun s => (T.δ st.2 l).map fun t => (s, t)
    | true, false => (S.δ st.1 l).map fun s => (s, st.2)
    | false, true => (T.δ st.2 l).map fun t => (st.1, t)
    | false, false => none

/-- The joint present after a joint prefix `p`: the pair of component presents at the cut. -/
def jointPresent (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (p : List L) : Option (σ × τ) :=
  (S.exec S.init (proj A p)).bind fun s => (T.exec T.init (proj B p)).map fun t => (s, t)

theorem sync_exec (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) :
    ∀ (w : List L), (∀ l ∈ w, A l = true ∨ B l = true) → ∀ s t,
      (sync A B S T).exec (s, t) w =
        (S.exec s (proj A w)).bind fun s' => (T.exec t (proj B w)).map fun t' => (s', t') := by
  intro w
  induction w with
  | nil => intro _ s t; simp [DLTS.exec, proj]
  | cons l w ih =>
    intro hw s t
    have ih' := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    have hl := hw l List.mem_cons_self
    have hstep : (sync A B S T).exec (s, t) (l :: w) =
        ((sync A B S T).δ (s, t) l).bind fun st => (sync A B S T).exec st w := rfl
    rw [hstep]
    cases hA : A l <;> cases hB : B l
    · simp [hA, hB] at hl
    · have hδ : (sync A B S T).δ (s, t) l = (T.δ t l).map fun t' => (s, t') := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = l :: proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hT : T.δ t l <;> cases hX : S.exec s (proj A w) <;>
        simp [DLTS.exec, hT, hX, ih']
    · have hδ : (sync A B S T).δ (s, t) l = (S.δ s l).map fun s' => (s', t) := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = l :: proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hS : S.δ s l <;> simp [DLTS.exec, hS, ih']
    · have hδ : (sync A B S T).δ (s, t) l =
          (S.δ s l).bind fun s' => (T.δ t l).map fun t' => (s', t') := by
        simp [sync, hA, hB]
      have pA : proj A (l :: w) = l :: proj A w := by simp [proj, List.filter_cons, hA]
      have pB : proj B (l :: w) = l :: proj B w := by simp [proj, List.filter_cons, hB]
      rw [hδ, pA, pB]
      cases hS : S.δ s l with
      | none => simp [DLTS.exec, hS]
      | some s1 =>
        cases hT : T.δ t l with
        | none =>
          cases hX : S.exec s1 (proj A w) <;> simp [DLTS.exec, hS, hT, hX]
        | some t1 => simp [DLTS.exec, hS, hT, ih']

theorem jointPresent_eq_sync (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (p : List L)
    (hp : ∀ l ∈ p, A l = true ∨ B l = true) :
    jointPresent A B S T p = (sync A B S T).exec (sync A B S T).init p :=
  (sync_exec A B S T p hp S.init T.init).symm

/-- `w` is a joint word for component runs `u`, `v`. -/
def JointWord (A B : L → Bool) (u v w : List L) : Prop :=
  proj A w = u ∧ proj B w = v ∧ ∀ l ∈ w, A l = true ∨ B l = true

/-- The joint present returns along `w`: it is defined and the same at two prefix positions. -/
def JointReturns (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) (w : List L) : Prop :=
  ∃ i j, i < j ∧ j ≤ w.length ∧ (jointPresent A B S T (w.take i)).isSome ∧
    jointPresent A B S T (w.take i) = jointPresent A B S T (w.take j)

theorem jointPresent_eq_some {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {p : List L}
    {st : σ × τ} :
    jointPresent A B S T p = some st ↔
      S.exec S.init (proj A p) = some st.1 ∧ T.exec T.init (proj B p) = some st.2 := by
  obtain ⟨s, t⟩ := st
  unfold jointPresent
  cases S.exec S.init (proj A p) <;> cases T.exec T.init (proj B p) <;> simp

theorem cuts_of_jointReturns {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {u v w : List L}
    (hw : JointWord A B u v w) (hr : JointReturns A B S T w) :
    ∃ a1 < u.length + 1, ∃ a2 < u.length + 1, ∃ b1 < v.length + 1, ∃ b2 < v.length + 1,
      a1 ≤ a2 ∧ b1 ≤ b2 ∧ (a1 ≠ a2 ∨ b1 ≠ b2) ∧
      proj B (u.take a1) = proj A (v.take b1) ∧ proj B (u.take a2) = proj A (v.take b2) ∧
      (present S u a1).isSome ∧ present S u a1 = present S u a2 ∧
      (present T v b1).isSome ∧ present T v b1 = present T v b2 := by
  obtain ⟨hA, hB, hcov⟩ := hw
  obtain ⟨i, j, hij, hj, hsome, heq⟩ := hr
  have hpre : w.take i <+: w.take j := by
    have e : w.take i = (w.take j).take i := by rw [List.take_take, Nat.min_eq_left hij.le]
    rw [e]
    exact List.take_prefix _ _
  obtain ⟨seg, hseg⟩ := hpre
  have hlen : seg ≠ [] := by
    intro hnil
    have := congrArg List.length hseg
    simp [hnil, List.length_take] at this
    omega
  have hsegw : ∀ l ∈ seg, l ∈ w := fun l hl =>
    List.mem_of_mem_take (hseg ▸ List.mem_append_right _ hl)
  have key : ∀ (C : L → Bool) (x : List L), proj C w = x → ∀ k,
      proj C (w.take k) = x.take (proj C (w.take k)).length ∧
        (proj C (w.take k)).length ≤ x.length := by
    intro C x hx k
    have hp : proj C (w.take k) <+: x := hx ▸ (List.take_prefix k w).filter C
    exact ⟨List.prefix_iff_eq_take.mp hp, hp.length_le⟩
  obtain ⟨kA1, lA1⟩ := key A u hA i
  obtain ⟨kA2, lA2⟩ := key A u hA j
  obtain ⟨kB1, lB1⟩ := key B v hB i
  obtain ⟨kB2, lB2⟩ := key B v hB j
  have hpA : proj A (w.take j) = proj A (w.take i) ++ proj A seg := by
    rw [← hseg]; simp [proj, List.filter_append]
  have hpB : proj B (w.take j) = proj B (w.take i) ++ proj B seg := by
    rw [← hseg]; simp [proj, List.filter_append]
  have comm : ∀ p : List L, proj B (proj A p) = proj A (proj B p) := by
    intro p
    simp only [proj, List.filter_filter]
    congr 1
    funext a
    exact Bool.and_comm _ _
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hsome
  have hst2 := heq ▸ hst
  rw [jointPresent_eq_some] at hst hst2
  refine ⟨_, Nat.lt_succ_of_le lA1, _, Nat.lt_succ_of_le lA2, _, Nat.lt_succ_of_le lB1, _,
    Nat.lt_succ_of_le lB2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpA, List.length_append]; omega
  · rw [hpB, List.length_append]; omega
  · by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    obtain ⟨e1, e2⟩ := hc
    rw [hpA, List.length_append] at e1
    rw [hpB, List.length_append] at e2
    have z1 : proj A seg = [] := List.eq_nil_of_length_eq_zero (by omega)
    have z2 : proj B seg = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil seg hlen
    rcases hcov l (hsegw l hl) with h | h
    · have : l ∈ proj A seg := List.mem_filter.mpr ⟨hl, h⟩
      rw [z1] at this; simp at this
    · have : l ∈ proj B seg := List.mem_filter.mpr ⟨hl, h⟩
      rw [z2] at this; simp at this
  · rw [← kA1, ← kB1, comm]
  · rw [← kA2, ← kB2, comm]
  · simp only [present, ← kA1, hst.1, Option.isSome_some]
  · simp only [present, ← kA1, ← kA2, hst.1, hst2.1]
  · simp only [present, ← kB1, hst.2, Option.isSome_some]
  · simp only [present, ← kB1, ← kB2, hst.2, hst2.2]

theorem jointReturns_of_disjoint {A B : L → Bool} {S : DLTS σ L} {T : DLTS τ L} {u v : List L}
    (hdisj : ∀ l, A l = true → B l = false) (hu : ∀ l ∈ u, A l = true)
    (hv : ∀ l ∈ v, B l = true) (hS : CompReturns S u) :
    JointWord A B u v (u ++ v) ∧ JointReturns A B S T (u ++ v) := by
  have hBu : ∀ l ∈ u, ¬ B l = «true» := fun l hl => by simp [hdisj l (hu l hl)]
  have hAv : ∀ l ∈ v, ¬ A l = «true» := fun l hl hA => by
    have := hdisj l hA
    rw [hv l hl] at this
    cases this
  have pAu : proj A u = u := List.filter_eq_self.mpr hu
  have pBv : proj B v = v := List.filter_eq_self.mpr hv
  have pBu : proj B u = [] := List.filter_eq_nil_iff.mpr hBu
  have pAv : proj A v = [] := List.filter_eq_nil_iff.mpr hAv
  have pre : ∀ a, a ≤ u.length →
      jointPresent A B S T ((u ++ v).take a) = (present S u a).map fun s => (s, T.init) := by
    intro a ha
    rw [List.take_append_of_le_length ha]
    have h1 : proj A (u.take a) = u.take a :=
      List.filter_eq_self.mpr fun l hl => hu l (List.mem_of_mem_take hl)
    have h2 : proj B (u.take a) = [] :=
      List.filter_eq_nil_iff.mpr fun l hl => hBu l (List.mem_of_mem_take hl)
    unfold jointPresent present
    rw [h1, h2]
    cases S.exec S.init (u.take a) <;> simp [DLTS.exec]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [proj] at pAu pAv ⊢; rw [List.filter_append, pAu, pAv, List.append_nil]
  · simp only [proj] at pBu pBv ⊢; rw [List.filter_append, pBu, pBv, List.nil_append]
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact Or.inl (hu l h)
    · exact Or.inr (hv l h)
  · obtain ⟨a1, a2, h12, h2, hsome, heq⟩ := hS
    refine ⟨a1, a2, h12, by simp; omega, ?_, ?_⟩
    · rw [pre a1 (by omega)]; simpa using hsome
    · rw [pre a1 (by omega), pre a2 h2, heq]

theorem present_map {σ L L' : Type*} {S : DLTS σ L} {S' : DLTS σ L'} {u : List L} (ρ : L → L') (h₀ : S'.init = S.init)
    (h : ∀ l ∈ u, ∀ s, S'.δ s (ρ l) = S.δ s l) (k : ℕ) : present S' (u.map ρ) k = present S u k := by
  have key : ∀ (w : List L), (∀ l ∈ w, ∀ s, S'.δ s (ρ l) = S.δ s l) → ∀ s, S'.exec s (w.map ρ) = S.exec s w := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons l w ih =>
      intro hw s
      simp only [List.map_cons, DLTS.exec, hw l (by simp), ih fun l hl => hw l (by simp [hl])]
  rw [present, present, ← List.map_take, h₀, key _ fun l hl => h l (List.mem_of_mem_take hl)]

end Sync

/-! ## A shared event and the same event made private -/

inductive Lab
  | s
  | s'
  | x
  | y
  | y'
  deriving DecidableEq

/-- `S`: 0 -s-> 1 -x-> 2 -s-> 0. -/
def Sc : DLTS ℕ Lab where
  init := 0
  δ := fun q l =>
    match q, l with
    | 0, .s => some 1
    | 1, .x => some 2
    | 2, .s => some 0
    | _, _ => none

/-- `T` with synchronizing label `k`: 0 -y-> 1 -k-> 0 -y'-> 2 -k-> 3. -/
def Tc (k : Lab) : DLTS ℕ Lab where
  init := 0
  δ := fun q l =>
    if l = k then
      match q with
      | 1 => some 0
      | 2 => some 3
      | _ => none
    else
      match q, l with
      | 0, .y => some 1
      | 0, .y' => some 2
      | _, _ => none

def uS : List Lab := [.s, .x, .s]

def vT (k : Lab) : List Lab := [.y, k, .y', k]

/-- `S`'s alphabet. -/
def AS : Lab → Bool
  | .s => true
  | .x => true
  | _ => false

/-- `T`'s alphabet when `s` is shared. -/
def BShared : Lab → Bool
  | .s => true
  | .y => true
  | .y' => true
  | _ => false

/-- `T`'s alphabet with its own private label `s'` in place of `s`. -/
def BPrivate : Lab → Bool
  | .s' => true
  | .y => true
  | .y' => true
  | _ => false

theorem S_returns : CompReturns Sc uS := ⟨0, 3, by decide, by decide, rfl, rfl⟩

theorem T_returns_shared : CompReturns (Tc .s) (vT .s) := ⟨0, 2, by decide, by decide, rfl, rfl⟩

theorem T_returns_private : CompReturns (Tc .s') (vT .s') :=
  ⟨0, 2, by decide, by decide, rfl, rfl⟩

theorem private_joint_returns :
    ∃ w, JointWord AS BPrivate uS (vT .s') w ∧ JointReturns AS BPrivate Sc (Tc .s') w :=
  ⟨_, jointReturns_of_disjoint (by intro l; cases l <;> decide) (by decide) (by decide) S_returns⟩

theorem shared_joint_word : JointWord AS BShared uS (vT .s) [.y, .s, .x, .y', .s] := by
  refine ⟨rfl, rfl, by decide⟩

theorem shared_no_joint_return (w : List Lab) (hw : JointWord AS BShared uS (vT .s) w) :
    ¬ JointReturns AS BShared Sc (Tc .s) w := by
  intro hr
  have hc := cuts_of_jointReturns hw hr
  revert hc
  decide +kernel

theorem present_private (k : ℕ) : present (Tc .s') (vT .s') k = present (Tc .s) (vT .s) k :=
  present_map (S := Tc .s) (S' := Tc .s') (u := vT .s) (fun l => if l = .s then .s' else l) rfl (by
    intro l hl s
    simp only [vT, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [Tc]) k

theorem shared_word_limits :
    (∃ w, proj AS w = uS ∧ proj BShared w = vT .s ∧ JointReturns AS BShared Sc (Tc .s) w) ∧
      ∀ B : Lab → Bool, B .s = false → ¬ ∃ w, proj B w = vT .s :=
  ⟨⟨[.y, .s, .x, .y', .s, .s'], rfl, rfl, 5, 6, by decide, by decide, rfl, rfl⟩, fun B hB ⟨w, hw⟩ => by
    have : Lab.s ∈ proj B w := hw ▸ by decide
    simp [proj, hB] at this⟩

end Cascade.Histories.JointReturns.DeterministicComposition
