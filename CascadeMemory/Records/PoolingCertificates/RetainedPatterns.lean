import CascadeMemory.FutureTests.Calculus.RestrictedClasses
import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Records that keep chosen patterns, and choices made before the reading

A record may keep joint patterns on any collection `𝒮` of coordinate sets; the order-`d` record keeps those on at most
`d` coordinates (`same_iff_patterns`).  Then the theorems on hit tests apply.  That some action from any stock, fixed
before the reading, is acceptable under every reading is preserved among the subfamilies of `B` exactly when for every
action `a` there is an action `b` whose failures in `B` are each refuted, by a kept pattern, against the cases of `B`
where `a` is acceptable (`exists_certain_iff`).  For one action and the order-`d` record this is `LocallyRefutable d`.
For several it suffices that each is locally refutable (`b = a`), but `b` may differ from `a`.

If which bay matters is itself uncertain, the assignment is one more coordinate.  Over all cases, certainty that the
assigned bay is good needs the assignment joined to each bay it can name, in some kept pattern, and nothing more
(`header_joined_iff`, where the assignment does not name itself or always the same bay, and some values are good and
some are not).

An answer to a real question that may be off by `δ` is such an action, and one exists exactly when the readings' values
lie pairwise within `2 * δ` (`exists_within_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*} {A : Sort*}

/-- The tests of a record that keeps, for each set `s` in `𝒮`, the joint patterns occurring on `s`. -/
def patterns (𝒮 : Set (Finset I)) : Set (Set (Case I V)) := {T | ∃ s ∈ 𝒮, ∃ x : Case I V, T = {y | ∀ i ∈ s, x i = y i}}

theorem same_iff_patterns {d : ℕ} {F G : Family I V} :
    Same d F G ↔ FutureTests.Calculus.Same (patterns {s | s.card ≤ d}) {x | F x} {x | G x} := by
  constructor
  · rintro ⟨h, h'⟩ _ ⟨s, hs, x, rfl⟩
    exact ⟨fun ⟨y, hy, e⟩ => let ⟨z, hz, e'⟩ := h y hy s hs; ⟨z, hz, fun i hi => (e i hi).trans (e' i hi)⟩,
      fun ⟨y, hy, e⟩ => let ⟨z, hz, e'⟩ := h' y hy s hs; ⟨z, hz, fun i hi => (e i hi).trans (e' i hi)⟩⟩
  · exact fun h => ⟨fun x hx s hs => (h _ ⟨s, hs, x, rfl⟩).1 ⟨x, hx, fun _ _ => rfl⟩,
      fun x hx s hs => (h _ ⟨s, hs, x, rfl⟩).2 ⟨x, hx, fun _ _ => rfl⟩⟩

theorem exists_certain_iff (𝒮 : Set (Finset I)) (B : Family I V) (C : A → Case I V → Prop) :
    (∀ F G : Family I V, F ≤ B → G ≤ B → FutureTests.Calculus.Same (patterns 𝒮) {x | F x} {x | G x} →
      ((∃ a, Certain F (C a)) ↔ ∃ a, Certain G (C a))) ↔
      ∀ a, ∃ b, ∀ x, B x → ¬ C b x → ∃ s ∈ 𝒮, ∀ y, B y → C a y → ¬ ∀ i ∈ s, x i = y i := by
  refine Iff.trans ?_
    ((FutureTests.Calculus.exists_subset_iff (patterns 𝒮) {x | B x} fun a => {x | C a x}).trans ?_)
  · exact ⟨fun h D E hD hE => h (· ∈ D) (· ∈ E) hD hE, fun h F G hF hG => h {x | F x} {x | G x} hF hG⟩
  refine forall_congr' fun a => exists_congr fun b => forall₃_congr fun x _ _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, z, rfl⟩, hx, h⟩
    exact ⟨s, hs, fun y hy hC e => h y hy hC fun i hi => (hx i hi).trans (e i hi)⟩
  · exact fun ⟨s, hs, h⟩ => ⟨_, ⟨s, hs, x, rfl⟩, fun _ _ => rfl, h⟩

theorem invariant_exists_certain_iff (d : ℕ) (B : Family I V) (C : A → Case I V → Prop) :
    Invariant d B (fun F => ∃ a, Certain F (C a)) ↔
      ∀ a, ∃ b, ∀ x, B x → ¬ C b x → ∃ s : Finset I, s.card ≤ d ∧ ∀ y, B y → C a y → ¬ ∀ i ∈ s, x i = y i := by
  simp only [Invariant, same_iff_patterns]
  exact exists_certain_iff _ B C

/-- `h` is an uncertain header assignment, one more coordinate of the case, and the bay `bay (x h)` is the one that
matters. -/
theorem header_joined_iff (𝒮 : Set (Finset I)) {h : I} {bay : V → I} (hh : ∀ v, bay v ≠ h)
    (hv : ∀ v, ∃ v', bay v' ≠ bay v) {good : V → Prop} {g b : V} (hg : good g) (hb : ¬ good b) :
    (∀ F G : Family I V, FutureTests.Calculus.Same (patterns 𝒮) {x | F x} {x | G x} →
      (Certain F (fun x => good (x (bay (x h)))) ↔ Certain G fun x => good (x (bay (x h))))) ↔
      ∀ v, ∃ s ∈ 𝒮, h ∈ s ∧ bay v ∈ s := by
  classical
  have key := exists_certain_iff 𝒮 (fun _ => True) fun (_ : Unit) (x : Case I V) => good (x (bay (x h)))
  simp only [exists_const, forall_const] at key
  refine Iff.trans ⟨fun H F G _ _ => H F G, fun H F G => H F G (fun _ _ => trivial) fun _ _ => trivial⟩
    (key.trans ⟨fun H v => ?_, fun H x hx => ?_⟩)
  · obtain ⟨v', hv'⟩ := hv v
    obtain ⟨s, hs, r⟩ := H (fun i => if i = h then v else if i = bay v then b else g) (by simp [hh, hb])
    refine ⟨s, hs, by_contra fun hn => ?_, by_contra fun hn => ?_⟩
    · refine r (fun i => if i = h then v' else if i = bay v then b else g) (by simp [hh, hv', hg]) fun i hi => ?_
      simp [ne_of_mem_of_not_mem hi hn]
    · refine r (fun i => if i = h then v else g) (by simp [hh, hg]) fun i hi => ?_
      simp [ne_of_mem_of_not_mem hi hn]
  · obtain ⟨s, hs, h₁, h₂⟩ := H (x h)
    exact ⟨s, hs, fun y hy e => hx (by rw [← e h h₁, ← e _ h₂] at hy; exact hy)⟩

theorem exists_within_iff {X : Type*} (F : Set X) (q : X → ℝ) (δ : ℝ) :
    (∃ a, ∀ x ∈ F, |q x - a| ≤ δ) ↔ ∀ x ∈ F, ∀ y ∈ F, |q x - q y| ≤ 2 * δ := by
  constructor
  · rintro ⟨a, h⟩ x hx y hy
    have := abs_le.1 (h x hx); have := abs_le.1 (h y hy)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h
    rcases F.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact ⟨0, by simp⟩
    have hb : BddAbove (q '' F) := ⟨q z + 2 * δ, by
      rintro _ ⟨x, hx, rfl⟩; linarith [(abs_le.1 (h x hx z hz)).2]⟩
    refine ⟨sSup (q '' F) - δ, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
    · have : sSup (q '' F) ≤ q x + 2 * δ := csSup_le ⟨_, z, hz, rfl⟩ (by
        rintro _ ⟨y, hy, rfl⟩; linarith [(abs_le.1 (h y hy x hx)).2])
      linarith
    · linarith [le_csSup hb ⟨x, hx, rfl⟩]

end Cascade.Records.PoolingCertificates
