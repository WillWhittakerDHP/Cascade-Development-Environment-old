import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation

/-!
# Reports whose designation can fail

A reading `read x : Option V` is `none` at the points where what the report is about does not exist.  Denying
a value may then require that something was read (`strict`) or not (`ifDenotes`), and the second is the negative
literal of `Lit`.  Whether contents still separate latent families depends on where they apply.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

variable {X Y V : Type*}

/-- Contents separate exactly when every point of the base satisfies one that no other point of the base with
the same observation satisfies. -/
theorem separating_iff {B : Set X} {C : Set (Set X)} {π : X → Y} :
    Separating B C π ↔ ∀ x ∈ B, ∃ φ ∈ C, x ∈ φ ∧ ∀ y ∈ B, y ∈ φ → π y = π x → y = x := by
  constructor
  · intro h x hx
    by_contra! H
    have : {y | y ∈ B ∧ π y = π x} = {y | (y ∈ B ∧ π y = π x) ∧ y ≠ x} := by
      refine h _ _ (fun _ h => h.1) (fun _ h => h.1.1) fun φ hφ => (Set.Subset.antisymm ?_
        (Set.image_mono fun y hy => ⟨hy.1.1, hy.2⟩))
      rintro _ ⟨y, ⟨hy, hyφ⟩, rfl⟩
      by_cases e : y = x
      · obtain ⟨z, hz, hzφ, hπ, hne⟩ := H φ hφ (e ▸ hyφ)
        exact ⟨z, ⟨⟨⟨hz, hπ⟩, hne⟩, hzφ⟩, hπ.trans hy.2.symm⟩
      · exact ⟨y, ⟨⟨hy, e⟩, hyφ⟩, rfl⟩
    exact (this.subset ⟨hx, rfl⟩ : _ ∧ x ≠ x).2 rfl
  · intro H F F' hF hF' h
    have key : ∀ G G' : Set X, G ⊆ B → G' ⊆ B → (∀ φ ∈ C, π '' (G ∩ φ) = π '' (G' ∩ φ)) → G ⊆ G' := by
      intro G G' hG hG' h x hx
      obtain ⟨φ, hφ, hxφ, hu⟩ := H x (hG hx)
      obtain ⟨y, ⟨hy, hyφ⟩, hπ⟩ := (h φ hφ).subset ⟨x, ⟨hx, hxφ⟩, rfl⟩
      exact hu y (hG' hy) hyφ hπ ▸ hy
    exact (key F F' hF hF' h).antisymm (key F' F hF' hF fun φ hφ => (h φ hφ).symm)

/-- The two denials of the value `r`.  The `ifDenotes` one is always the negative literal; the `strict` one is
only where the reading never fails. -/
theorem denial_holds_iff {L : Type*} (l : L) (read : X → Option V) (r : V) :
    {x | ∀ s, read x = some s → s ≠ r} = Lit.holds ⟨l, {x | read x = some r}, false⟩ ∧
      ({x | ∃ s, read x = some s ∧ s ≠ r} = Lit.holds ⟨l, {x | read x = some r}, false⟩ ↔
        ∀ x, read x ≠ none) := by
  simp only [Lit.holds, Set.ext_iff, Set.mem_setOf_eq, Bool.false_eq_true, if_false, Set.mem_compl_iff]
  constructor
  · intro x; cases read x <;> simp
  · refine forall_congr' fun x => ?_
    cases read x <;> simp

/-- **Separation by value reports that can fail** holds exactly when any two distinct points of the base with
the same observation are both read, and read differently.  If the failure itself is also a content,
`separating_of_fibres` applies with `read` as its map, and it is enough that they are read differently. -/
theorem separating_values_iff {B : Set X} {π : X → Y} (read : X → Option V) :
    Separating B (insert Set.univ {φ | ∃ r, φ = {x | read x = some r}}) π ↔
      ∀ x ∈ B, ∀ y ∈ B, π x = π y → x ≠ y → read x ≠ none ∧ read x ≠ read y := by
  rw [separating_iff]
  constructor
  · intro H x hx y hy hπ hne
    obtain ⟨φ, rfl | ⟨r, rfl⟩, hxφ, hu⟩ := H x hx
    · exact absurd (hu y hy trivial hπ.symm).symm hne
    · have hxr : read x = some r := hxφ
      exact ⟨by simp [hxr], fun h => hne (hu y hy (h.symm.trans hxr) hπ.symm).symm⟩
  · intro H x hx
    cases hr : read x with
    | none => exact ⟨_, .inl rfl, trivial, fun y hy _ hπ => by_contra fun hne =>
        (H x hx y hy hπ.symm (Ne.symm hne)).1 hr⟩
    | some r => exact ⟨_, .inr ⟨r, rfl⟩, hr, fun y hy hyr hπ => by_contra fun hne =>
        (H x hx y hy hπ.symm (Ne.symm hne)).2 (hr.trans (Eq.symm hyr))⟩

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
