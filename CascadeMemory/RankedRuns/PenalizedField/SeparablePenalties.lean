import CascadeMemory.Inquiry.Wanted
import CascadeMemory.RankedRuns.PenalizedField.PenaltyBounds

/-!
# Penalties on two further questions

One penalty on each of two further questions, applied together or in succession, is the penalty
`ρ₁ b₁ + ρ₂ b₂` on the pair.  The two one-question records do not decide the field after both
(`one_question_records_insufficient`).  For finite penalties, tables agree iff they agree on being feasible anywhere
and on each block of two rows and two columns, the rest closed off, under each penalty that leaves both tables an answer
(`field_separable_iff_blocks`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.PenalizedField

open Set FinitePenalty

variable {Q B B₁ B₂ : Type*}

theorem one_question_records_insufficient :
    ∃ c c' : Bool → Bool × Bool → ℕ∞, (∀ ρ : Bool → ℕ∞, field c (ρ ∘ Prod.fst) = field c' (ρ ∘ Prod.fst)) ∧
      (∀ ρ : Bool → ℕ∞, field c (ρ ∘ Prod.snd) = field c' (ρ ∘ Prod.snd)) ∧
      ∃ ρ₁ ρ₂ : Bool → ℕ∞, field c (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) ≠ field c' (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) := by
  refine ⟨fun q b => if q = xor b.1 b.2 then 0 else ⊤, fun _ _ => 0, fun ρ => ?_, fun ρ => ?_,
    pt false, pt false, fun h => ?_⟩
  · ext q
    simp only [field, mem_ofPred_eq, Prod.exists, Prod.forall, Bool.forall_bool, Bool.exists_bool, Function.comp]
    cases q <;> simp
  · ext q
    simp only [field, mem_ofPred_eq, Prod.exists, Prod.forall, Bool.forall_bool, Bool.exists_bool, Function.comp]
    cases q <;> simp; tauto
  · have := Set.ext_iff.1 h true
    simp [field, pt] at this

/-- Costs above the least total cost do not matter. -/
private lemma field_congr_above {c : Q → B → ℕ∞} {ρ σ : B → ℕ∞} {b₀ : B}
    (h₀ : b₀ ∈ RankedRuns.Field.Best (m c + σ))
    (h : ∀ b, ρ b = σ b ∨ m c b₀ + σ b₀ < ρ b ∧ m c b₀ + σ b₀ < σ b) : field c ρ = field c σ := by
  have e₀ : ρ b₀ = σ b₀ := (h b₀).resolve_right fun h => absurd h.2 (not_lt.2 le_add_self)
  have hm : ∀ b, m c b₀ + σ b₀ ≤ m c b + σ b := h₀.2
  suffices H : RankedRuns.Field.Best (m c + ρ) = RankedRuns.Field.Best (m c + σ) by
    ext q; rw [mem_field_iff, mem_field_iff, H]
  ext b
  constructor
  · rintro ⟨hf, hb⟩
    have hle : m c b + ρ b ≤ m c b₀ + σ b₀ := e₀ ▸ hb b₀
    have e : ρ b = σ b := (h b).resolve_right fun h => absurd h.1 (not_lt.2 (le_add_self.trans hle))
    exact ⟨show m c b + σ b < ⊤ from e ▸ hf, fun b' => show m c b + σ b ≤ _ from (e ▸ hle).trans (hm b')⟩
  · rintro ⟨hf, hb⟩
    have hle : m c b + σ b ≤ m c b₀ + σ b₀ := hb b₀
    have e : ρ b = σ b := (h b).resolve_right fun h => absurd h.2 (not_lt.2 (le_add_self.trans hle))
    refine ⟨show m c b + ρ b < ⊤ from e ▸ hf, fun b' => show m c b + ρ b ≤ m c b' + ρ b' from ?_⟩
    rcases h b' with h' | h'
    · rw [e, h']; exact hb b'
    · rw [e]; exact hle.trans (h'.1.le.trans le_add_self)

private lemma pr_raise (f : B → ℕ) (u v : B) : (∀ x, finPen f x ≤ pr u v (f u) (f v) x) ∧
    pr u v (f u) (f v) u = finPen f u ∧ pr u v (f u) (f v) v = finPen f v := by
  refine ⟨fun x => ?_, ?_, ?_⟩ <;> simp only [finPen, pr] <;> split_ifs <;> simp_all

theorem field_separable_iff_blocks (c c' : Q → B₁ × B₂ → ℕ∞) :
    (∀ (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ), field c (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) =
        field c' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd)) ↔
      ((∃ p, Feas c p) ↔ ∃ p, Feas c' p) ∧ ∀ a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂,
        let σ := pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd
        (field c σ).Nonempty → (field c' σ).Nonempty → field c σ = field c' σ := by
  have fin (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ) :
      finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd = finPen fun p => ρ₁ p.1 + ρ₂ p.2 := by
    ext p; simp [finPen]
  constructor
  · intro H
    refine ⟨?_, fun a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ => ?_⟩
    · rw [← field_nonempty_iff c, ← field_nonempty_iff c', ← fin 0 0, H]
    intro σ h h'
    have large (d : Q → B₁ × B₂ → ℕ∞) (h : (field d σ).Nonempty) : ∃ N : ℕ, ∀ L ≥ N,
        field d (finPen (prF a₁ a₂ x₁ x₂ L) ∘ Prod.fst + finPen (prF b₁ b₂ y₁ y₂ L) ∘ Prod.snd) = field d σ := by
      obtain ⟨q, hq⟩ := h
      obtain ⟨p₀, h₀, -⟩ := mem_field_iff.1 hq
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (show m d p₀ + σ p₀ < ⊤ from h₀.1).ne
      refine ⟨n + 1, fun L hL => field_congr_above h₀ fun p => ?_⟩
      have hL' : (n : ℕ∞) < L := by exact_mod_cast hL
      have hA : finPen (prF a₁ a₂ x₁ x₂ L) p.1 = pr a₁ a₂ x₁ x₂ p.1 ∨
          finPen (prF a₁ a₂ x₁ x₂ L) p.1 = L ∧ pr a₁ a₂ x₁ x₂ p.1 = ⊤ := by
        simp only [finPen, prF, pr]; split_ifs <;> simp
      have hB : finPen (prF b₁ b₂ y₁ y₂ L) p.2 = pr b₁ b₂ y₁ y₂ p.2 ∨
          finPen (prF b₁ b₂ y₁ y₂ L) p.2 = L ∧ pr b₁ b₂ y₁ y₂ p.2 = ⊤ := by
        simp only [finPen, prF, pr]; split_ifs <;> simp
      rw [← hn]
      simp only [σ, Pi.add_apply, Function.comp_apply]
      rcases hA with hA | ⟨hA, hA'⟩
      · rcases hB with hB | ⟨hB, hB'⟩
        · exact .inl (by rw [hA, hB])
        · exact .inr ⟨by rw [hB]; exact hL'.trans_le le_add_self, by simp [hB']⟩
      · exact .inr ⟨by rw [hA]; exact hL'.trans_le le_self_add, by simp [hA']⟩
    obtain ⟨N, hN⟩ := large c h
    obtain ⟨N', hN'⟩ := large c' h'
    rw [← hN _ (le_max_left N N'), ← hN' _ (le_max_right N N'), H]
  · rintro ⟨hE, H⟩ ρ₁ ρ₂
    have key : ∀ d d' : Q → B₁ × B₂ → ℕ∞, ((∃ p, Feas d p) → ∃ p, Feas d' p) →
        (∀ a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂, let σ := pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd
          (field d σ).Nonempty → (field d' σ).Nonempty → field d σ = field d' σ) →
        field d (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) ⊆
          field d' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) := by
      intro d d' hE H q hq
      by_contra hq'
      obtain ⟨p, hp, hS⟩ := mem_field_iff.1 hq
      obtain ⟨p', hp'⟩ := hE ⟨p, feas_of_mem_best hp⟩
      obtain ⟨r, hr⟩ := best_nonempty_fin hp' fun p => ρ₁ p.1 + ρ₂ p.2
      rw [← fin] at hr
      obtain ⟨u1, u2, u3⟩ := pr_raise ρ₁ p.1 r.1
      obtain ⟨v1, v2, v3⟩ := pr_raise ρ₂ p.2 r.2
      have hσr : pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) r.1 + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) r.2 =
          finPen ρ₁ r.1 + finPen ρ₂ r.2 := by rw [u3, v3]
      obtain ⟨h1, h2⟩ := separates_of_raise
        (σ := pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) ∘ Prod.fst + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) ∘ Prod.snd)
        (fun x => add_le_add (u1 x.1) (v1 x.2)) (by simp [u2, v2]) hσr hp hS hr.2 hq'
      refine h2 (H _ _ _ _ _ _ _ _ ⟨q, h1⟩ ?_ ▸ h1)
      obtain ⟨s, hs⟩ := (RankedRuns.Field.best_nonempty_iff (m d' +
        (pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) ∘ Prod.fst + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) ∘ Prod.snd))).2
        ⟨r, by
          simp only [RankedRuns.Field.Feasible, mem_ofPred_eq, Pi.add_apply, Function.comp_apply, hσr]
          exact hr.1⟩
      obtain ⟨q', hq'⟩ := S_nonempty (feas_of_mem_best hs)
      exact ⟨q', mem_field_iff.2 ⟨s, hs, hq'⟩⟩
    exact (key c c' hE.1 H).antisymm (key c' c hE.2 fun a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ h h' =>
      (H a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ h' h).symm)

/-- For an answer offered at the pair `t` and not at `s`: the comparison of `t` with `s` that separable penalties are
expected to reveal.  The pairs share a coordinate, or are together cheaper than the two other corners, by at least `2`
if both corners offer the answer too. -/
def Exposed (c : Q → B₁ × B₂ → ℕ∞) (q : Q) (t s : B₁ × B₂) : Prop :=
  t.1 = s.1 ∨ t.2 = s.2 ∨ m c t + m c s < m c (t.1, s.2) + m c (s.1, t.2) ∧
    (q ∈ S c (t.1, s.2) → q ∈ S c (s.1, t.2) → m c t + m c s + 1 < m c (t.1, s.2) + m c (s.1, t.2))

/-- The proposed least record for finite separable penalties when every pair is feasible in both tables: the argmin
sets, and the least-cost differences at the exposed comparisons. -/
def separable_record : Cascade.Wanted :=
  ⟨∀ (Q B₁ B₂ : Type) (c c' : Q → B₁ × B₂ → ℕ∞), (∀ p, Feas c p) → (∀ p, Feas c' p) →
    ((∀ (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ), field c (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) =
        field c' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd)) ↔
      (∀ p, S c p = S c' p) ∧ ∀ q t s, q ∈ S c t → q ∉ S c s → Exposed c q t s ∨ Exposed c' q t s →
        m c t + m c' s = m c' t + m c s)⟩

end Cascade.RankedRuns.PenalizedField
