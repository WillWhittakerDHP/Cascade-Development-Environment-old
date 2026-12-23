import Cascade.Assembly

/-!
# Assembly order as middle exchange, for pairs and for histories

For the image compatibility, assembling before or after redescribing both parts gives the same family iff the
redescription of pairs has middle exchange (`order_image_iff_middleExchange`).

That concerns fixed families of parts and says nothing about evolution.  For histories let `h` be what is retained of the
joint state at each stage.  Recording a joint history gives a record each of whose steps some joint step
fits (`recorded_steps`).  Every such record, of any positive number of steps, comes from
one joint history iff at every cut the states in
which a joint history with the record so far can end have middle exchange with the next step
(`histories_exact_iff`).  It is enough that the retained data determine what the past says about the state at the cut
(`Cascade.Relational.me_of_leftSat`).  The two orders can agree for the parts at every stage and not for
histories (`static_exact_histories_not`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Order

open Relational

theorem order_image_iff_middleExchange {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'} {Γ₁ : Set X} {Γ₂ : Set Y}
    {K : X → Y → Prop} :
    thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆ assembleThen f g Γ₁ Γ₂ K ↔
      MiddleExchange (fun p (m : X × Y) => (m.1 ∈ Γ₁ ∧ m.2 ∈ Γ₂) ∧ Prod.map f g m = p) (Prod.map f g)
        (fun m (_ : Unit) => K m.1 m.2) := by
  rw [order_exact_iff_image]
  constructor
  · rintro H _ _ ⟨_, ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, rfl⟩, rfl⟩, ⟨x₀, y₀⟩, e, hK⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨x', hx', y', hy', h₁, h₂, hK'⟩ := H x hx y hy x₀ y₀ e₁ e₂ hK
    exact ⟨(x', y'), ⟨⟨hx', hy'⟩, Prod.ext h₁ h₂⟩, hK'⟩
  · intro H x hx y hy x₀ y₀ e₁ e₂ hK
    obtain ⟨⟨x', y'⟩, ⟨⟨hx', hy'⟩, e⟩, hK'⟩ :=
      H (f x, g y) () ⟨_, ⟨(x, y), ⟨⟨hx, hy⟩, rfl⟩, rfl⟩, (x₀, y₀), Prod.ext e₁ e₂, hK⟩
    exact ⟨x', hx', y', hy', (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2, hK'⟩

section Histories

variable {M N : Type} (S : ℕ → M → M → Prop) (h : M → N)

/-- Some joint history of `n` steps has the record `c` and ends in `m`.  The step `S i` at stage `i` may carry the
compatibility of the parts, and an input or label. -/
def EndsAt (n : ℕ) (c : ℕ → N) (m : M) : Prop :=
  ∃ r : ℕ → M, (∀ i < n, S i (r i) (r (i + 1))) ∧ (∀ i ≤ n, h (r i) = c i) ∧ r n = m

/-- Each step of the record `c` is that of some joint step; different steps need not share a joint state. -/
def StepsFit (n : ℕ) (c : ℕ → N) : Prop := ∀ i < n, ∃ m m', S i m m' ∧ h m = c i ∧ h m' = c (i + 1)

variable {S h}

theorem recorded_steps {n : ℕ} {c : ℕ → N} {m : M} (H : EndsAt S h n c m) : StepsFit S h n c := by
  obtain ⟨r, hs, hr, -⟩ := H
  exact fun i hi => ⟨r i, r (i + 1), hs i hi, hr i hi.le, hr (i + 1) hi⟩

theorem histories_exact_iff :
    (∀ n c, StepsFit S h (n + 1) c → ∃ m, EndsAt S h (n + 1) c m) ↔
      ∀ n, MiddleExchange (EndsAt S h n) h fun m v => ∃ m', S n m m' ∧ h m' = v := by
  constructor
  · rintro H n c v ⟨_, ⟨m, hm, rfl⟩, m₀, e, m₁, hs, rfl⟩
    have hn : h m = c n := by obtain ⟨r, -, hr, rfl⟩ := hm; exact hr n le_rfl
    have hc : ∀ i ≤ n, Function.update c (n + 1) (h m₁) i = c i := fun i hi => by simp [show i ≠ n + 1 by omega]
    obtain ⟨_, r, hr, hr', -⟩ := H n (Function.update c (n + 1) (h m₁)) fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hc i hi.le, hc (i + 1) hi]
        exact recorded_steps hm i hi
      · exact ⟨m₀, m₁, hs, by rw [hc i le_rfl, e, hn], by simp⟩
    exact ⟨r n, ⟨r, fun i hi => hr i (by omega), fun i hi => (hr' i (by omega)).trans (hc i hi), rfl⟩,
      r (n + 1), hr n (by omega), by simpa using hr' (n + 1) le_rfl⟩
  · intro H n c hc
    have step : ∀ k ≤ n, (∃ m, EndsAt S h k c m) → ∃ m, EndsAt S h (k + 1) c m := by
      rintro k hk ⟨m, hm⟩
      obtain ⟨m₀, m₁, hs, e₀, e₁⟩ := hc k (by omega)
      have hk : h m = c k := by obtain ⟨r, -, hr, rfl⟩ := hm; exact hr k le_rfl
      obtain ⟨_, ⟨r, hr, hr', rfl⟩, m', hs', e'⟩ :=
        H k c (c (k + 1)) ⟨_, ⟨m, hm, rfl⟩, m₀, e₀.trans hk.symm, m₁, hs, e₁⟩
      refine ⟨m', Function.update r (k + 1) m', fun i hi => ?_, fun i hi => ?_, by simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · simpa [show i ≠ k + 1 by omega, show i ≠ k by omega] using hr i hi
        · simpa using hs'
      · rcases Nat.le_succ_iff.1 hi with hi | rfl
        · simpa [show i ≠ k + 1 by omega] using hr' i hi
        · simpa using e'
    have key : ∀ k ≤ n, ∃ m, EndsAt S h (k + 1) c m := fun k hk => by
      induction k with
      | zero =>
        obtain ⟨m₀, -, -, e₀, -⟩ := hc 0 (by omega)
        exact step 0 hk ⟨m₀, fun _ => m₀, by simp, by simp [e₀], rfl⟩
      | succ k ih => exact step _ hk (ih (by omega))
    exact key n le_rfl

/-- One part is hidden and can only pass from `false` to `true`; the other has one state, and nothing is
retained.  Two steps each fit, and no joint history has both. -/
theorem static_exact_histories_not :
    let h : Bool × Unit → Unit × Unit := Prod.map (fun _ => ()) id
    let S : ℕ → Bool × Unit → Bool × Unit → Prop := fun _ m m' => m.1 = false ∧ m'.1 = true
    (∀ K : Bool → Unit → Prop, assembleThen (fun _ => ()) id Set.univ Set.univ K =
        thenAssemble (fun _ : Bool => ()) id Set.univ Set.univ fun x' (y' : Unit) => ∃ x₀ y₀, () = x' ∧ id y₀ = y' ∧ K x₀ y₀) ∧
      StepsFit S h 2 (fun _ => ((), ())) ∧ ¬ ∃ m, EndsAt S h 2 (fun _ => ((), ())) m := by
  refine ⟨fun K => ?_, fun _ _ => ⟨(false, ()), (true, ()), ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  · exact (assembleThen_le fun x y hK => ⟨x, y, rfl, rfl, hK⟩).antisymm
      (order_exact_iff_image.2 fun _ _ _ _ x₀ y₀ e₁ e₂ hK => ⟨x₀, trivial, y₀, trivial, e₁, e₂, hK⟩)
  · rintro ⟨_, r, hr, -⟩
    exact absurd ((hr 0 (by omega)).2.symm.trans (hr 1 (by omega)).1) (by decide)

end Histories

end Cascade.Assembly.Order
