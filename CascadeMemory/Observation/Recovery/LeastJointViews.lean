import CascadeMemory.Observation.Recovery.NeverSeenHorizon

/-!
# When a target has a least self-updating view beside the readings

A target is augmented until its next value follows from its present value and the readings supplied to the observer.
If the supplied readings, with the present and next value of the target, determine the next readings, one such
augmentation leaves the least joint information (`isGreatest_jointViews`); the whole record from any date on
determines its successor by itself.  In general the joint views are the subspaces of `mem_jointViews_iff`, whose
condition on `A x` passes to intersections but not to sums.  So there may be no greatest one, as for any fixed
number of consecutive readings in `ConsecutiveReadings.not_exists_isGreatest`: one reading is the plain observer,
two are an observer with feedthrough, more are an observer that also reads ahead.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.LeastJointViews

variable {K V Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

/-- The states that a self-updating augmentation of the target `F` and the supplied readings together cannot tell
from `0`.  `R` is the kernel of the supplied readings and `P` that of the augmented target; the inclusion
`P ⊓ R ≤ P.comap A` is the closure condition of `Observers.functional_closure_iff`.  A larger member carries less
joint information, so a least joint view is a greatest member. -/
def jointViews (A : Module.End K V) (R : Submodule K V) (F : V →ₗ[K] Z) : Set (Submodule K V) :=
  {Q | ∃ P ≤ LinearMap.ker F, P ⊓ R ≤ P.comap A ∧ P ⊓ R = Q}

theorem mem_jointViews_iff {A : Module.End K V} {R : Submodule K V} {F : V →ₗ[K] Z} {Q : Submodule K V} :
    Q ∈ jointViews A R F ↔
      Q ≤ LinearMap.ker F ⊓ (LinearMap.ker F).comap A ⊓ R ∧ ∀ x ∈ Q, A x ∈ R → A x ∈ Q := by
  constructor
  · rintro ⟨P, hF, hP, rfl⟩
    exact ⟨fun x hx => ⟨⟨hF hx.1, hF (hP hx)⟩, hx.2⟩, fun x hx hA => ⟨hP hx, hA⟩⟩
  · rintro ⟨hQ, h⟩
    have e : (Q ⊔ Q.map A) ⊓ R = Q := by
      refine le_antisymm ?_ (le_inf le_sup_left fun x hx => (hQ hx).2)
      rintro _ ⟨hx, hR⟩
      obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      exact Q.add_mem hy (h z hz (by simpa using R.sub_mem hR (hQ hy).2))
    refine ⟨Q ⊔ Q.map A, sup_le (fun x hx => (hQ hx).1.1) ?_, ?_, e⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hQ hx).1.2
    · rw [e]
      exact fun x hx => Submodule.mem_sup_right ⟨x, hx, rfl⟩

theorem isGreatest_jointViews (A : Module.End K V) {R : Submodule K V} (F : V →ₗ[K] Z)
    (hR : LinearMap.ker F ⊓ (LinearMap.ker F).comap A ⊓ R ≤ R.comap A) :
    IsGreatest (jointViews A R F) (neverSeen A F ⊓ R) := by
  have h0 := (isGreatest_neverSeen A F).1
  refine ⟨mem_jointViews_iff.2 ⟨fun x hx => ⟨⟨h0.2 hx.1, h0.2 (h0.1 hx.1)⟩, hx.2⟩,
    fun x hx hA => ⟨h0.1 hx.1, hA⟩⟩, fun Q hQ => ?_⟩
  obtain ⟨hQ, h⟩ := mem_jointViews_iff.1 hQ
  exact le_inf ((isGreatest_neverSeen A F).2 ⟨fun x hx => h x hx (hR (hQ hx)), fun x hx => (hQ hx).1.1⟩)
    fun x hx => (hQ hx).2

namespace ConsecutiveReadings

/-- `f' = g`, `g' = h`, `h' = 0`, beside a register `c₀, …, c_{r+1}` that shifts by one place at each step. -/
def A (r : ℕ) : Module.End ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) where
  toFun x := (x.2.1, x.2.2.1, 0, fun i => if h : i.1 + 1 < r + 2 then x.2.2.2 ⟨i + 1, h⟩ else 0)
  map_add' x y := by ext <;> simp; split_ifs <;> simp
  map_smul' a x := by ext <;> simp

/-- The reading `c₀`. -/
def C (r : ℕ) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj 0 ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _

lemma mem_unobSub_iff {r : ℕ} (N : ℕ) (hN : N ≤ r + 2) (x : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :
    x ∈ unobSub (A r) (C r) N ↔ ∀ i : Fin (r + 2), i.1 < N → x.2.2.2 i = 0 := by
  have : ∀ k x (h : k < r + 2), C r ((A r ^ k) x) = x.2.2.2 ⟨k, h⟩ := by
    intro k
    induction k with
    | zero => intro x h; rfl
    | succ k ih =>
      intro x h
      rw [pow_succ, Module.End.mul_apply, ih _ (by omega)]
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
  rw [mem_unobSub]
  exact ⟨fun h i hi => by rw [← this i x i.2, h i hi], fun h k hk => by rw [this k x (by omega), h _ hk]⟩

theorem not_exists_isGreatest (r : ℕ) :
    ¬ ∃ Q, IsGreatest (jointViews (A r) (unobSub (A r) (C r) (r + 1)) (LinearMap.fst ℚ ℚ _)) Q := by
  rintro ⟨_, ⟨P, hPF, hP, rfl⟩, hub⟩
  have hR := fun x => mem_unobSub_iff (r := r) (r + 1) (by omega) x
  -- one augmentation tracks `f, g, h`, the other `f, g + c_r, h + c_{r+1}`
  let P₁ : Submodule ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :=
    { carrier := {x | x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0}
      add_mem' := fun ha hb => by simp_all
      zero_mem' := by simp
      smul_mem' := fun a x hx => by simp_all }
  let P₂ : Submodule ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :=
    { carrier := {x | x.1 = 0 ∧ x.2.1 + x.2.2.2 ⟨r, by omega⟩ = 0 ∧ x.2.2.1 + x.2.2.2 ⟨r + 1, by omega⟩ = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp; linear_combination ha.2.1 + hb.2.1,
        by simp; linear_combination ha.2.2 + hb.2.2⟩
      zero_mem' := by simp
      smul_mem' := fun a x hx => ⟨by simp [hx.1], by simp [← mul_add, hx.2.1], by simp [← mul_add, hx.2.2]⟩ }
  let d : Fin (r + 2) → ℚ := fun i => if i.1 = r + 1 then 1 else 0
  have hd : ∀ a b c : ℚ, ∀ t : ℚ, (a, b, c, t • d) ∈ unobSub (A r) (C r) (r + 1) := fun a b c t =>
    (hR _).2 fun i hi => by simp [d, show i.1 ≠ r + 1 by omega]
  have h₁ : ((0, 0, 0, (1 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P :=
    (hub ⟨P₁, fun x hx => hx.1, fun x hx => ⟨hx.1.2.1, hx.1.2.2, rfl⟩, rfl⟩ ⟨⟨rfl, rfl, rfl⟩, hd _ _ _ _⟩).1
  have h₂ : ((0, 0, -1, (1 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P := by
    refine (hub ⟨P₂, fun x hx => hx.1, fun x hx => ?_, rfl⟩ ⟨⟨rfl, by simp [d], by simp [d]⟩, hd _ _ _ _⟩).1
    have h0 := (hR x).1 hx.2 ⟨r, by omega⟩ (by simp)
    refine ⟨?_, ?_, ?_⟩
    · show x.2.1 = 0
      simpa [h0] using hx.1.2.1
    · simpa [A] using hx.1.2.2
    · simp [A]
  have h₃ : ((0, 0, 1, (0 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P := by
    simpa using P.sub_mem h₁ h₂
  have e : ∀ a b c : ℚ, A r (a, b, c, (0 : ℚ) • d) = (b, c, 0, (0 : ℚ) • d) := fun a b c => by simp [A]; rfl
  have h₄ := hP ⟨h₃, hd _ _ _ _⟩
  rw [Submodule.mem_comap, e] at h₄
  have h₅ := hP ⟨h₄, hd _ _ _ _⟩
  rw [Submodule.mem_comap, e] at h₅
  exact one_ne_zero (hPF h₅)

end ConsecutiveReadings

end Cascade.Observation.Recovery.LeastJointViews
