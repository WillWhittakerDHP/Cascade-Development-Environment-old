import CascadeMemory.Form.Graph.Certificates.CutsAndBundles

/-!
# Which installations a disconnection certificate may merge

A partition of the installations is admissible for `(s, t)` when the pooled graph of every block
leaves `t` unreachable from `s`. These are the partitions along which a certificate can be measurable.
They are closed under refinement but not under join, so there may be no coarsest one; each lies below a
maximal one, and an admissible partition is maximal iff no two of its blocks can be merged, so on a finite
family merging blocks two at a time until no merger is admissible ends at a maximal one. For the
network `edgeNetwork H` of a graph `H` the admissible partitions are the proper colourings of `H`, so
finding one with the fewest blocks is at least as hard as graph colouring.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

variable {V Sel : Type*}

/-- The edges of the installations in `S`, taken together, do not lead from `s` to `t`. -/
def PoolSeparates (E : Sel → V → V → Prop) (s t : V) (S : Set Sel) : Prop :=
  ¬ ReflTransGen (fun x y => ∃ σ ∈ S, E σ x y) s t

/-- No block of the partition `r` pools to a connection from `s` to `t`. By
`exists_measurable_cert_iff_admissible` this is all that a translation keeping only the block of each
installation has to respect in order to certify disconnection still. -/
def Admissible (E : Sel → V → V → Prop) (s t : V) (r : Setoid Sel) : Prop :=
  ∀ σ, PoolSeparates E s t {τ | r τ σ}

variable {E : Sel → V → V → Prop} {s t : V}

theorem PoolSeparates.subset {S T : Set Sel} (h : PoolSeparates E s t T) (hST : S ⊆ T) :
    PoolSeparates E s t S :=
  fun hr => h (ReflTransGen.mono (fun _ _ ⟨σ, hσ, e⟩ => ⟨σ, hST hσ, e⟩) _ _ hr)

theorem exists_measurable_cert_iff_admissible {B : Type*} (π : Sel → B) :
    (∃ I, Cert E s t I ∧ FibreMeasurable π I) ↔ Admissible E s t (Setoid.ker π) :=
  exists_measurable_cert_iff E s t π

theorem Admissible.of_le {r r' : Setoid Sel} (h : Admissible E s t r) (hr : r' ≤ r) :
    Admissible E s t r' :=
  fun σ => (h σ).subset fun _ hτ => hr hτ

theorem admissible_bot_iff : Admissible E s t ⊥ ↔ ∀ σ, ¬ ReflTransGen (E σ) s t := by
  simp [Admissible, PoolSeparates]

/-- Neither `Sel` nor `V` need be finite. -/
theorem Admissible.exists_le_maximal {r : Setoid Sel} (h : Admissible E s t r) :
    ∃ m, r ≤ m ∧ Maximal (Admissible E s t) m := by
  refine zorn_le_nonempty₀ {r | Admissible E s t r} (fun c hc hchain y hy => ?_) r h
  have up : ∀ {a b}, a ∈ c → b ∈ c → ∃ m ∈ c, a ≤ m ∧ b ≤ m := fun {a b} ha hb =>
    (hchain.total ha hb).elim (fun h => ⟨b, hb, h, le_rfl⟩) fun h => ⟨a, ha, le_rfl, h⟩
  refine ⟨⟨fun a b => ∃ m ∈ c, m a b, fun a => ⟨y, hy, y.refl a⟩,
    fun ⟨m, hm, h⟩ => ⟨m, hm, m.symm h⟩, fun ⟨m, hm, h⟩ ⟨n, hn, h'⟩ => ?_⟩,
    fun σ hσ => ?_, fun m hm _ _ h => ⟨m, hm, h⟩⟩
  · obtain ⟨k, hk, hmk, hnk⟩ := up hm hn
    exact ⟨k, hk, k.trans (hmk h) (hnk h')⟩
  · suffices ∀ v, ReflTransGen (fun x y => ∃ τ, (∃ m ∈ c, m τ σ) ∧ E τ x y) s v →
        ∃ m ∈ c, ReflTransGen (fun x y => ∃ τ, m τ σ ∧ E τ x y) s v by
      obtain ⟨m, hm, hr⟩ := this t hσ
      exact hc hm σ hr
    intro v hv
    induction hv with
    | refl => exact ⟨y, hy, .refl⟩
    | tail _ e ih =>
      obtain ⟨m, hm, hr⟩ := ih
      obtain ⟨τ, ⟨n, hn, hτ⟩, e⟩ := e
      obtain ⟨k, hk, hmk, hnk⟩ := up hm hn
      exact ⟨k, hk, (ReflTransGen.mono (fun _ _ ⟨ρ, hρ, e⟩ => ⟨ρ, hmk hρ, e⟩) _ _ hr).tail ⟨τ, hnk hτ, e⟩⟩

theorem Admissible.maximal_iff {r : Setoid Sel} (h : Admissible E s t r) :
    Maximal (Admissible E s t) r ↔
      ∀ σ τ, ¬ r σ τ → ¬ PoolSeparates E s t ({ρ | r ρ σ} ∪ {ρ | r ρ τ}) := by
  refine ⟨fun hm σ τ hστ hp => ?_, fun hm => ⟨h, fun r' h' hr σ τ hστ => ?_⟩⟩
  · -- merge the blocks of `σ` and `τ`
    classical
    let f : Sel → Quotient r := fun ρ => if r ρ τ then ⟦σ⟧ else ⟦ρ⟧
    have hf : ∀ ρ, f ρ = if r ρ τ then ⟦σ⟧ else ⟦ρ⟧ := fun _ => rfl
    have hle : r ≤ Setoid.ker f := fun a b hab => by
      have : r a τ ↔ r b τ := ⟨r.trans (r.symm hab), r.trans hab⟩
      simp only [Setoid.ker_def, hf, this, Quotient.sound hab]
    refine hστ (hm.le_of_ge (y := Setoid.ker f) (fun ρ => ?_) hle ?_)
    · by_cases hρ : f ρ = ⟦σ⟧
      · refine hp.subset fun a (ha : f a = f ρ) => ?_
        rw [hρ, hf] at ha
        split_ifs at ha with h1
        exacts [.inr h1, .inl (Quotient.exact ha)]
      · have hρτ : ¬ r ρ τ := fun h1 => hρ (by simp [hf, h1])
        refine (h ρ).subset fun a (ha : f a = f ρ) => ?_
        by_cases h1 : r a τ
        · exact absurd (ha.symm.trans (by simp [hf, h1])) hρ
        · exact Quotient.exact (by simpa only [hf, h1, hρτ, if_false] using ha)
    · simp [Setoid.ker_def, hf]
  · by_contra hn
    exact hm σ τ hn ((h' τ).subset (Set.union_subset (fun _ hρ => r'.trans (hr hρ) hστ)
      fun _ hρ => hr hρ))

/-- The certificate of the three-vertex example: all installations at `0`, only `true` at `1`. -/
theorem E3_cert_explicit : Cert E3 0 2 ![Set.univ, {true}, ∅] := by
  refine ⟨by simp, by simp, ?_⟩
  rintro (_ | _) x y ⟨rfl, rfl⟩ <;> simp

/-- `0 → 1 → 2` with its two edges in different installations and a third, `2`, that has neither. -/
def splitRoute (σ x y : Fin 3) : Prop := σ = 0 ∧ x = 0 ∧ y = 1 ∨ σ = 1 ∧ x = 1 ∧ y = 2

/-- The empty installation may be merged with either of the others but not with both, so a
coarsest admissible partition need not exist. -/
theorem no_greatest_admissible :
    Admissible splitRoute 0 2 (Setoid.ker ![true, false, true]) ∧
      Admissible splitRoute 0 2 (Setoid.ker ![true, false, false]) ∧
      ∀ m, ¬ IsGreatest {r | Admissible splitRoute 0 2 r} m := by
  have key : ∀ f : Fin 3 → Bool, f 0 ≠ f 1 → Admissible splitRoute 0 2 (Setoid.ker f) := by
    intro f hf σ h
    by_cases h0 : f σ = f 0
    · have := rtg_invariant {v : Fin 3 | v ≠ 2} (by
        rintro x y ⟨τ, hτ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ _
        · exact (by decide : (1 : Fin 3) ≠ 2)
        · exact absurd (h0.symm.trans hτ.symm) hf) h (by decide : (0 : Fin 3) ≠ 2)
      exact this rfl
    · have := rtg_invariant {v : Fin 3 | v = 0} (by
        rintro x y ⟨τ, hτ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ hx
        · exact absurd hτ.symm h0
        · exact absurd hx (by decide)) h rfl
      exact absurd this (by decide)
  have h1 := key ![true, false, true] (by decide)
  have h2 := key ![true, false, false] (by decide)
  refine ⟨h1, h2, fun m hm => hm.1 0 ?_⟩
  have h20 : m 2 0 := hm.2 h1 (rfl : (![true, false, true] : Fin 3 → Bool) 2 = _)
  have h12 : m 1 2 := hm.2 h2 (rfl : (![true, false, false] : Fin 3 → Bool) 1 = _)
  exact .tail (.single ⟨0, m.refl 0, .inl ⟨rfl, rfl, rfl⟩⟩)
    ⟨1, m.trans h12 h20, .inr ⟨rfl, rfl, rfl⟩⟩

/-- One installation for each vertex of `H`, and a middle vertex `some (some (u, v))` for each adjacent
pair, entered from `none` in installation `u` and left for `some none` in installation `v`. -/
def edgeNetwork {W : Type*} (H : SimpleGraph W) (w : W) (x y : Option (Option (W × W))) : Prop :=
  ∃ u v, H.Adj u v ∧
    (w = u ∧ x = none ∧ y = some (some (u, v)) ∨ w = v ∧ x = some (some (u, v)) ∧ y = some none)

theorem edgeNetwork_admissible_iff {W C : Type*} (H : SimpleGraph W) (c : W → C) :
    Admissible (edgeNetwork H) none (some none) (Setoid.ker c) ↔ ∀ u v, H.Adj u v → c u ≠ c v := by
  refine ⟨fun h u v huv hc => h v ?_, fun h w hr => ?_⟩
  · exact .tail (.single ⟨u, hc, u, v, huv, .inl ⟨rfl, rfl, rfl⟩⟩)
      ⟨v, rfl, u, v, huv, .inr ⟨rfl, rfl, rfl⟩⟩
  · have := rtg_invariant {x | x = none ∨ ∃ u v, x = some (some (u, v)) ∧ c u = c w} (by
      rintro x y ⟨a, ha, u, v, huv, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ hx
      · exact .inr ⟨a, v, rfl, ha⟩
      · obtain hx | ⟨u', v', hx, hu⟩ := hx
        · cases hx
        · cases hx
          exact absurd (hu.trans ha.symm) (h _ _ huv)) hr (.inl rfl)
    simp at this

end Cascade.Form.Graph.Certificates.CutsAndBundles
