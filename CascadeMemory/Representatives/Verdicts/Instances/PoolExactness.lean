import CascadeMemory.Representatives.Verdicts.Instances.ExcursionPooling

/-!
# When a pool answers one route question exactly

`pool_exact_of_jointUpTo` asks that any `m` pooled excursion edges lie together in one member.  For one fixed family less
suffices.

* For one question it is enough that each least set of pooled edges that yields the route lies in one member
  (`pool_exact_of_minimal`).  Joint realization of any `m` pooled edges gives this condition, and the condition is
  weaker: two members with one excursion each that do not compose satisfy it for every question, and at `m = 2` their two
  edges lie in no common member.
* If excursions have positive length and the family is nonempty, the pool is exact for a target `T`, from every set of
  sources and within the budgets, iff every pooled excursion followed by one member's walk to `T` can be replaced by one
  member's walk to `T` from the same vertex that is no longer and uses no more excursions (`pool_exact_iff_replace`).
  The replacement may be a different walk: in `Through` the pooled walk through `u` lies in no member, and the condition
  holds (`Through.replace`).
-/

set_option autoImplicit false

namespace Cascade.Representatives.Instances.ExcursionPooling

open Excursion.Pooling

variable {V : Type} {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)} {T : V → Prop} {ℓ m : ℕ}

theorem pool_exact_of_minimal {S : V → Prop}
    (h : ∀ L : Finset (Edge V), Minimal (fun L => RouteC Ein (fun j x y => (j, x, y) ∈ L) S T ℓ m) L →
      (∀ e ∈ L, edgeSat (pool Fm) e) → ∃ σ ∈ Fm, ∀ e ∈ L, edgeSat σ e) :
    RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m := by
  classical
  refine ⟨fun ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩ => ?_, fun ⟨σ, hσ, r⟩ => r.mono_exc (pool_mono hσ)⟩
  obtain ⟨L, -, hpool, hrun⟩ := edges_of_csteps w
  obtain ⟨L', hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun L => RouteC Ein (fun j x y => (j, x, y) ∈ L) S T ℓ m) L.toFinset
    ⟨a, c, k, n, ha, hc, h1, h2, hn, hrun _ fun e he => List.mem_toFinset.2 he⟩
  obtain ⟨σ, hσ, hL⟩ := h L' hmin fun e he => hpool e (List.mem_toFinset.1 (hle he))
  exact ⟨σ, hσ, hmin.1.mono_exc fun j x y he => hL (j, x, y) he⟩

theorem pool_exact_iff_replace (hne : Fm.Nonempty) (hpos : ∀ σ ∈ Fm, ∀ x y, ¬ σ 0 x y) :
    (∀ S : V → Prop, ∀ ℓ' ≤ ℓ, ∀ m' ≤ m, (RouteC Ein (pool Fm) S T ℓ' m' ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ' m')) ↔
      ∀ j x y, pool Fm j x y → ∀ σ ∈ Fm, ∀ n k b, T b → CSteps Ein σ n k y b → n + 1 ≤ m → j + k ≤ ℓ →
        ∃ τ ∈ Fm, RouteC Ein τ (· = x) T (j + k) (n + 1) := by
  have pos {j x y} (h : pool Fm j x y) : 1 ≤ j := by
    obtain ⟨σ, hσ, h⟩ := h
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hpos σ hσ x y (h0 ▸ h)
  constructor
  · intro h j x y he σ hσ n k b hb w hn hk
    have := pos he
    exact (h _ _ hk _ hn).1 ⟨x, b, j + k, n + 1, rfl, hb, by omega, le_rfl, le_rfl, .exc he (w.mono (pool_mono hσ))⟩
  · intro h S ℓ' hℓ m' hm
    have key : ∀ {n k a b}, CSteps Ein (pool Fm) n k a b → T b → n ≤ m → k ≤ ℓ →
        ∃ σ ∈ Fm, ∃ n' ≤ n, ∃ k' ≤ k, ∃ b', T b' ∧ (1 ≤ k → 1 ≤ k') ∧ CSteps Ein σ n' k' a b' := by
      intro n k a b w hb
      induction w with
      | nil a => exact fun _ _ => hne.imp fun σ hσ => ⟨hσ, 0, le_rfl, 0, le_rfl, a, hb, id, .nil a⟩
      | inStep he _ ih =>
        intro hn hk
        obtain ⟨σ, hσ, n', hn', k', hk', b', hb', -, w'⟩ := ih hb hn (by omega)
        exact ⟨σ, hσ, n', hn', 1 + k', by omega, b', hb', by omega, .inStep he w'⟩
      | exc he _ ih =>
        intro hn hk
        obtain ⟨σ, hσ, n', hn', k', hk', b', hb', -, w'⟩ := ih hb (by omega) (by omega)
        obtain ⟨τ, hτ, _, c, k'', n'', rfl, hc, h1, h2, h3, w''⟩ :=
          h _ _ _ he σ hσ n' k' b' hb' w' (by omega) (by omega)
        exact ⟨τ, hτ, n'', by omega, k'', by omega, c, hc, fun _ => h1, w''⟩
    refine ⟨fun ⟨a, b, k, n, ha, hb, h1, h2, hn, w⟩ => ?_, fun ⟨σ, hσ, r⟩ => r.mono_exc (pool_mono hσ)⟩
    obtain ⟨σ, hσ, n', hn', k', hk', b', hb', hp, w'⟩ := key w hb (by omega) (by omega)
    exact ⟨σ, hσ, a, b', k', n', ha, hb', hp h1, by omega, by omega, w'⟩

theorem Through.replace {j : ℕ} {x y : Fin 4} (he : pool Through.Fm j x y) {σ : ℕ → Fin 4 → Fin 4 → Prop} {n k : ℕ}
    (w : CSteps Through.Ein σ n k y 3) (hσ : σ ∈ Through.Fm) :
    ∃ τ ∈ Through.Fm, RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
  have one : ∀ {x}, σA 1 x 3 ∨ σB 1 x 3 → j = 1 → ∃ τ ∈ Through.Fm, RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
    rintro x (h | h) rfl
    exacts [⟨σA, .inl rfl, x, 3, 1, 1, rfl, rfl, le_rfl, by omega, by omega, .exc (k := 0) h (.nil 3)⟩,
      ⟨σB, .inr rfl, x, 3, 1, 1, rfl, rfl, le_rfl, by omega, by omega, .exc (k := 0) h (.nil 3)⟩]
  have two : x = 0 → y ≠ 3 → j = 1 → ∃ τ ∈ Through.Fm, RouteC Through.Ein τ (· = x) (· = 3) (j + k) (n + 1) := by
    rintro rfl hy rfl
    have : 1 ≤ n ∧ 1 ≤ k := by
      cases w with
      | nil => exact (hy rfl).elim
      | inStep h _ => exact h.elim
      | exc h _ =>
        obtain rfl | rfl := hσ
        all_goals have := h.1; omega
    exact ⟨σA, .inl rfl, 0, 3, 2, 2, rfl, rfl, by omega, by omega, by omega, member_walk⟩
  obtain ⟨_, rfl | rfl, h⟩ := he
  · obtain ⟨hj, ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    exacts [two hx (by decide) hj, two hx (by decide) hj, one (.inl ⟨rfl, by simp⟩) hj]
  · obtain ⟨hj, rfl, rfl⟩ := h
    exact one (.inr ⟨rfl, rfl, rfl⟩) hj

end Cascade.Representatives.Instances.ExcursionPooling
