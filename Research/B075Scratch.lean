import CascadeMemory.Organization.Supplier.Splicing
open Cascade Cascade.Reference Cascade.Organization.Supplier.Realization Cascade.Organization.Supplier.Splicing

namespace B075Scratch

def Explains (O : Org) (b : ℕ) (K : List Key) (p : Key → Prop) : Prop :=
  ∀ k ∈ K, (O.atoms.holds k b ↔ p k)

-- formalizer-2's statement, from `exists_fits_iff`
theorem one_organization_iff {T : Type} [Fintype T] {K : T → List Key} {p : T → Key → Prop} {s : T → ℕ}
    (hs : Function.Injective s)
    (h : ∀ t, ∃ O : Org, O.wellFormed = true ∧ Explains O (s t) (K t) (p t)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ t, Explains O (s t) (K t) (p t)) ↔
      ¬ ∃ X c t t', (.member X ∈ K t ∧ p t (.member X)) ∧ .inComponent X c ∈ K t' ∧ p t' (.inComponent X c) := by
  classical
  let r := Finset.univ.toList.flatMap fun t => (K t).map fun k => ((k, s t), decide (p t k))
  have mem : ∀ {k b v}, ((k, b), v) ∈ r ↔ ∃ t, k ∈ K t ∧ s t = b ∧ decide (p t k) = v := by
    intro k b v; simp only [r, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t, k', hk, ⟨rfl, e⟩, e'⟩; exact ⟨t, hk, e, e'⟩
    · rintro ⟨t, hk, e, e'⟩; exact ⟨t, k, hk, ⟨rfl, e⟩, e'⟩
  have fit : ∀ O : Org, Fits O.atoms r ↔ ∀ t, Explains O (s t) (K t) (p t) := by
    intro O
    constructor
    · intro hf t k hk; simpa using hf _ (mem.2 ⟨t, hk, rfl, rfl⟩)
    · rintro hf ⟨⟨k, b⟩, v⟩ he
      obtain ⟨t, hk, rfl, rfl⟩ := mem.1 he
      simpa using hf t k hk
  simp only [← fit]
  rw [exists_fits_iff, and_iff_right]
  · refine not_congr ⟨?_, ?_⟩
    · rintro ⟨X, c, b, b', h1, h2⟩
      obtain ⟨t, a1, -, a2⟩ := mem.1 h1
      obtain ⟨t', a1', -, a2'⟩ := mem.1 h2
      exact ⟨X, c, t, t', ⟨a1, by simpa using a2⟩, a1', by simpa using a2'⟩
    · rintro ⟨X, c, t, t', ⟨a, a'⟩, b, b'⟩
      exact ⟨X, c, s t, s t', mem.2 ⟨t, a, rfl, by simpa using a'⟩, mem.2 ⟨t', b, rfl, by simpa using b'⟩⟩
  · intro X b
    by_cases hb : ∃ t, s t = b
    · obtain ⟨t, rfl⟩ := hb
      obtain ⟨O, w, hO⟩ := h t
      refine ⟨O, w, ?_⟩
      rintro ⟨⟨k, b⟩, v⟩ he
      obtain ⟨he, hc⟩ := List.mem_filter.1 he
      obtain ⟨t', hk, rfl, rfl⟩ := mem.1 he
      obtain rfl := hs (of_decide_eq_true hc).2
      simpa using hO k hk
    · refine ⟨⟨1, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => []⟩, by decide, ?_⟩
      rintro ⟨⟨k, b'⟩, v⟩ he
      obtain ⟨he, hc⟩ := List.mem_filter.1 he
      obtain ⟨t', -, e, -⟩ := mem.1 he
      exact absurd ⟨t', e.trans (of_decide_eq_true hc).2⟩ hb

-- an amount `1 ≤ q ≤ Q` that `b` can carry to `Y`, smaller amounts included: read as the length `Q + 1 - q`
theorem amounts (carries : ℕ → ℕ → ℕ → Prop) (Q : ℕ) (anti : ∀ b Y q, carries b Y (q + 1) → carries b Y q)
    (Ys bs : List ℕ) :
    ∃ O : Org, O.wellFormed = true ∧
      ∀ Y ∈ Ys, ∀ b ∈ bs, ∀ q, 1 ≤ q → q ≤ Q → (O.atoms.reaches b Y (Q + 1 - q) ↔ carries b Y q) := by
  have mono : ∀ b Y q q', q' ≤ q → carries b Y q → carries b Y q' := fun b Y q q' h => by
    induction h with
    | refl => exact id
    | step _ ih => exact fun h => ih (anti _ _ _ h)
  have hA : Organizational ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False,
      fun b Y ℓ => 1 ≤ ℓ ∧ carries b Y (Q + 1 - ℓ)⟩ :=
    ⟨fun _ _ => by simp, fun Y b ℓ h => ⟨by omega, mono _ _ _ _ (by omega) h.2⟩, fun _ _ h => h.elim,
      fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩
  obtain ⟨O, w, -, -, h⟩ := exists_org_agree hA
    (Ys.flatMap fun Y => (List.range (Q + 1)).map fun q => .reaches Y (Q + 1 - q)) bs 0
  refine ⟨O, w, fun Y hY b hb q h1 h2 => ?_⟩
  refine (h (.reaches Y (Q + 1 - q)) (List.mem_flatMap.2 ⟨Y, hY, List.mem_map.2
    ⟨q, List.mem_range.2 (by omega), rfl⟩⟩) b hb).trans ?_
  simp only [Atoms.holds, show Q + 1 - (Q + 1 - q) = q by omega]
  exact and_iff_right (by omega)

end B075Scratch
