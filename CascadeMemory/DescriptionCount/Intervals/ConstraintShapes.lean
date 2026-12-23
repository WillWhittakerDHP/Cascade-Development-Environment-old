import CascadeMemory.DescriptionCount.Intervals.GraftClosure

/-!
# Constraint shapes that keep a set of vectors flip-connected

A constraint shape is a Boolean relation; imposing it repeatedly on tuples of descriptions, repetitions allowed,
cuts out sets of vectors.  All of these are flip-connected if and only if, for one value `b`, every shape is
`Settable b` (`flipConnected_iff_settable`).  A free family is settable at both values.  A lone implication
`{00, 01, 11}` is flip-connected but settable at neither: imposed both ways round it leaves `{00, 11}`.

Settability also places the endpoints of the count: at `true` the greatest count is the number of coordinates that
can be `true`, at `false` the least is the number that must be.  The other endpoint is not a coordinatewise
quantity (`RealizableSets.lean`).
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount.Intervals

open Relation Function

variable {ι κ : Type} [DecidableEq ι]

/-- In any member, a coordinate that takes the value `b` somewhere in `S` can be set to `b`: graft-closure
restricted to the value `b`. -/
def Settable (b : Bool) (S : Set (ι → Bool)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, ∀ i, u i = b → update v i b ∈ S

/-- The sets cut out by finitely many (at least one) constraints with shapes in `Γ`, each imposed on a tuple `σ` of
coordinates, possibly with repetitions. -/
inductive Imposed (Γ : Set (Σ m, Set (Fin m → Bool))) {ι : Type} : Set (ι → Bool) → Prop
  | one {r} (hr : r ∈ Γ) (σ : Fin r.1 → ι) : Imposed Γ {v | v ∘ σ ∈ r.2}
  | inter {S T} : Imposed Γ S → Imposed Γ T → Imposed Γ (S ∩ T)

theorem Imposed.comap {Γ : Set (Σ m, Set (Fin m → Bool))} {S : Set (ι → Bool)} (h : Imposed Γ S) (σ : ι → κ) :
    Imposed Γ {v : κ → Bool | v ∘ σ ∈ S} := by
  induction h with
  | one hr τ => exact .one hr (σ ∘ τ)
  | inter _ _ h1 h2 => exact .inter h1 h2

section Endpoints
variable [Fintype ι] {b : Bool} {S : Set (ι → Bool)}

private theorem Settable.reach (hS : Settable b S) {v : ι → Bool} (hv : v ∈ S) :
    ∃ m ∈ S, ReflTransGen (FlipAdj S) v m ∧ ReflTransGen (FlipAdj S) m v ∧ ∀ i, m i = b ↔ ∃ u ∈ S, u i = b := by
  classical
  suffices ∀ s : Finset ι, ∃ m ∈ S, ReflTransGen (FlipAdj S) v m ∧ ReflTransGen (FlipAdj S) m v ∧
      ∀ i ∈ s, (∃ u ∈ S, u i = b) → m i = b by
    obtain ⟨m, hm, h1, h2, h⟩ := this Finset.univ
    exact ⟨m, hm, h1, h2, fun i => ⟨fun e => ⟨m, hm, e⟩, h i (Finset.mem_univ i)⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, .refl, .refl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, h1, h2, h⟩ := ih
    by_cases ha : ∃ u ∈ S, u a = b
    · obtain ⟨u, hu, e⟩ := ha
      have hm' := hS m hm u hu a e
      refine ⟨_, hm', h1.tail ⟨hm, hm', a, fun j hj => (update_of_ne hj _ _).symm⟩,
        .head ⟨hm', hm, a, fun j hj => update_of_ne hj _ _⟩ h2, fun i hi hu => ?_⟩
      by_cases hia : i = a
      · simp [hia]
      · rw [update_of_ne hia]; exact h i ((Finset.mem_insert.1 hi).resolve_left hia) hu
    · exact ⟨m, hm, h1, h2, fun i hi hu => (Finset.mem_insert.1 hi).elim (fun e => absurd (e ▸ hu) ha)
        fun hi => h i hi hu⟩

theorem Settable.flipConnected (hS : Settable b S) : FlipConnected S := fun v hv w hw => by
  obtain ⟨m, _, h1, -, hm⟩ := hS.reach hv
  obtain ⟨m', _, -, h2, hm'⟩ := hS.reach hw
  have : m = m' := funext fun i => by have := (hm i).trans (hm' i).symm; revert this; cases b <;> simp
  exact h1.trans (this ▸ h2)

open Classical in
theorem Settable.isGreatest (hS : Settable true S) (hne : S.Nonempty) :
    IsGreatest (wt '' S) (Finset.univ.filter fun i => ∃ v ∈ S, v i = true).card := by
  obtain ⟨m, hm, -, -, h⟩ := hS.reach hne.some_mem
  refine ⟨⟨m, hm, by simp [wt, h]⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.card_le_card fun i hi => by simp at hi ⊢; exact ⟨v, hv, hi⟩

open Classical in
theorem Settable.isLeast (hS : Settable false S) (hne : S.Nonempty) :
    IsLeast (wt '' S) (Finset.univ.filter fun i => ∀ v ∈ S, v i = true).card := by
  obtain ⟨m, hm, -, -, h⟩ := hS.reach hne.some_mem
  have h' : ∀ i, m i = true ↔ ∀ v ∈ S, v i = true := fun i => by
    have := not_congr (h i); simpa using this
  refine ⟨⟨m, hm, by simp [wt, h']⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.card_le_card fun i hi => by simp at hi ⊢; exact hi v hv

end Endpoints

theorem mixClosed_iff_settable (S : Set (ι → Bool)) : MixClosed S ↔ ∀ b, Settable b S := by
  rw [mixClosed_iff_graft]
  exact ⟨fun h b v hv u hu i e => e ▸ h v hv u hu i, fun h v hv u hu i => h _ v hv u hu i rfl⟩

private theorem Settable.of_shapes {Γ : Set (Σ m, Set (Fin m → Bool))} {b : Bool}
    (h : ∀ r ∈ Γ, Settable b r.2) {S : Set (ι → Bool)} (hS : Imposed Γ S) : Settable b S := by
  induction hS with
  | inter _ _ h1 h2 => exact fun v hv u hu i e => ⟨h1 v hv.1 u hu.1 i e, h2 v hv.2 u hu.2 i e⟩
  | @one r hr σ =>
    intro v hv u hu i e
    -- set the tuple's entries equal to `i` one at a time
    suffices ∀ s : Finset (Fin r.1), (fun k => if k ∈ s ∧ σ k = i then b else v (σ k)) ∈ r.2 by
      convert this Finset.univ using 1
      funext k; simp [update_apply]
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | insert a s _ ih =>
      by_cases ha : σ a = i
      · convert h r hr _ ih _ hu a (by simp [ha, e]) using 1
        funext k
        by_cases hk : k = a <;> simp [hk, ha, update_apply]
      · convert ih using 2 with k
        by_cases hk : k = a <;> simp [hk, ha]

/-- The step of the converse: a set not settable at `b` yields, by identifying coordinates, one in which two
coordinates can each be `b` but never both. -/
private theorem exists_exclusive {Γ : Set (Σ m, Set (Fin m → Bool))} (b : Bool)
    (hΓ : ∀ (ι : Type) [Finite ι] (S : Set (ι → Bool)), Imposed Γ S → FlipConnected S) :
    ∀ n, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Set (ι → Bool)), Fintype.card ι = n → Imposed Γ S →
      ¬ Settable b S → ∃ T : Set (Bool ⊕ Bool → Bool), Imposed Γ T ∧ (∀ v ∈ T, ¬ (v (.inl false) = b ∧ v (.inl true) = b)) ∧
        Sum.elim (fun z => if z then !b else b) id ∈ T ∧ Sum.elim (fun z => if z then b else !b) id ∈ T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro ι _ _ S hn hS hb
  by_cases hm : ∃ i k : ι, i ≠ k ∧ ¬ Settable b {w : {j // j ≠ k} → Bool | (fun j => if h : j = k then
      (if h' : i ≠ k then w ⟨i, h'⟩ else b) else w ⟨j, h⟩) ∈ S}
  · obtain ⟨i, k, hik, h⟩ := hm
    refine IH _ ?_ {j // j ≠ k} _ rfl ?_ h
    · rw [← hn]; exact Fintype.card_subtype_lt (x := k) (by simp)
    · convert hS.comap (fun j => if h : j = k then (⟨i, hik⟩ : {j // j ≠ k}) else ⟨j, h⟩) using 3 with w
      constructor <;> intro h <;> convert h using 1 <;> funext j <;> by_cases hj : j = k <;> simp [hj, hik]
  push_neg at hm
  -- identified coordinates can be set together
  have merge : ∀ i k, i ≠ k → ∀ v ∈ S, v k = v i → ∀ u ∈ S, u k = u i → u i = b →
      update (update v i b) k b ∈ S := by
    intro i k hik v hv ev u hu eu e
    have key : ∀ x ∈ S, x k = x i → (fun j : {j // j ≠ k} => x j) ∈ {w : {j // j ≠ k} → Bool |
        (fun j => if h : j = k then (if h' : i ≠ k then w ⟨i, h'⟩ else b) else w ⟨j, h⟩) ∈ S} := by
      intro x hx ex
      convert hx using 1
      funext j; by_cases hj : j = k <;> simp [hj, hik, ex]
    have := hm i k hik _ (key v hv ev) _ (key u hu eu) ⟨i, hik⟩ e
    convert this using 1
    funext j
    by_cases hj : j = k <;> by_cases hj' : j = i <;> simp [hj, hj', hik, update_apply]
  simp only [Settable, not_forall] at hb
  obtain ⟨p₀, hp₀, u, hu, i, hui, hpi⟩ := hb
  sorry

theorem flipConnected_iff_settable (Γ : Set (Σ m, Set (Fin m → Bool))) :
    (∀ (ι : Type) [Finite ι] (S : Set (ι → Bool)), Imposed Γ S → FlipConnected S) ↔
      ∃ b, ∀ r ∈ Γ, Settable b r.2 := by
  classical
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have (b : Bool) := by
      obtain ⟨r, hr, hb⟩ := hc b
      exact exists_exclusive b h _ _ r.2 rfl (Imposed.one hr id) hb
    obtain ⟨T, hT, hT', h1, h2⟩ := this true
    obtain ⟨U, hU, hU', h3, h4⟩ := this false
    have := h _ _ (hT.inter hU) _ ⟨h1, h4⟩ _ ⟨h2, h3⟩
    sorry
  · rintro ⟨b, hb⟩ ι _ S hS
    have := Fintype.ofFinite ι
    exact (Settable.of_shapes hb hS).flipConnected

end Cascade.DescriptionCount.Intervals
