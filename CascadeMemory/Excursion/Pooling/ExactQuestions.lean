import CascadeMemory.Excursion.Pooling.OneExcursion

/-!
# For which route questions the union of a family is exact

Among the classes "at most `m` excursions", union pooling is exact on all nonempty families for `m ≤ 1` alone.
A single question outside those classes can still be exact on every nonempty family. If some route without
excursions already answers it, then both sides are true, whatever the budget (`pool_exact_of_inside`); if no point
is a source, then both sides are false.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Pooling

theorem pool_exact_iff_le_one {m : ℕ} :
    (∀ (V : Type) (Ein : V → V → Prop) (Fm : Set (ℕ → V → V → Prop)) (S T : V → Prop) (ℓ : ℕ), Fm.Nonempty →
      (RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m)) ↔ m ≤ 1 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨hp, hn⟩ := Examples.Correlated.not_exact_of_two_le (m := m) (by omega)
    exact hn ((h _ _ _ _ _ _ ⟨_, Or.inl rfl⟩).1 hp)
  · rintro hm V Ein Fm S T ℓ ⟨σ₀, h₀⟩
    constructor
    · rintro ⟨a, c, k, n, ha, hc, h1, h2, hn, w⟩
      obtain ⟨σ, hσ, w⟩ := single_of_pool h₀ w (hn.trans hm)
      exact ⟨σ, hσ, a, c, k, n, ha, hc, h1, h2, hn, w⟩
    · rintro ⟨σ, hσ, r⟩
      exact r.mono_exc fun j x y h => ⟨σ, hσ, h⟩

theorem pool_exact_of_inside {V : Type} {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)}
    (hne : Fm.Nonempty) {S T : V → Prop} {ℓ : ℕ} (h : RouteC Ein (fun _ _ _ => False) S T ℓ 0) :
    (∀ m, RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m) ∧
      (RouteW (Summary Ein (pool Fm)) S T ℓ ↔ ∃ σ ∈ Fm, RouteW (Summary Ein σ) S T ℓ) := by
  have key σ m : RouteC Ein σ S T ℓ m := (h.mono_exc fun _ _ _ => False.elim).mono_budget (Nat.zero_le m)
  have keyW σ : RouteW (Summary Ein σ) S T ℓ := routeW_iff_exists_routeC.2 ⟨0, key σ 0⟩
  exact ⟨fun m => ⟨fun _ => hne.imp fun σ hσ => ⟨hσ, key σ m⟩, fun _ => key _ m⟩,
    fun _ => hne.imp fun σ hσ => ⟨hσ, keyW σ⟩, fun _ => keyW _⟩

end Cascade.Excursion.Pooling
