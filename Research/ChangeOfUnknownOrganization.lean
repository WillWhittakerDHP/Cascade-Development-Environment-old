import CascadeMemory.Organization.Supplier.Realization

/-!
# Did the organization change, or only the state?

A thing is followed over finitely many dates.  Its state at `t` is the bearer `s t` where it is, and at each date some
keys are read there: is it a constituent or a member of a whole, in a component of it, does it reach it in so many
steps.  The organization is any well-formed `Cascade.Org`; nobody has described it.

Suppose the readings of each date are explained by some organization, perhaps another at each date, with the thing at
a different bearer each time.

* One unchanged organization explains them all, the thing having moved, iff no whole is read to have the thing as a
  member at one date and to have it in a component at another (`one_organization_iff`).  Such a pair of readings
  tells a change of organization wherever the thing was at either date.
* Changing organizations also explain them with the thing at one fixed bearer throughout (`fixed_state_explains`).  So
  these readings never tell a change of state.

`Examples.member_then_component` is a record that tells a change of organization.
-/

set_option autoImplicit false

namespace Cascade.State.Present.UnknownOrganization
open Cascade.Reference Cascade.Organization.Supplier.Realization

/-- The organization answers the keys `K` at the bearer `b` as `p` says. -/
def Explains (O : Org) (b : ℕ) (K : List Key) (p : Key → Prop) : Prop :=
  ∀ k ∈ K, (O.atoms.holds k b ↔ p k)

variable {T : Type} [Fintype T] {K : T → List Key} {p : T → Key → Prop} {s : T → ℕ}

theorem one_organization_iff (hs : Function.Injective s)
    (h : ∀ t, ∃ O : Org, O.wellFormed = true ∧ Explains O (s t) (K t) (p t)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ t, Explains O (s t) (K t) (p t)) ↔
      ¬ ∃ X c t t', (.member X ∈ K t ∧ p t (.member X)) ∧ .inComponent X c ∈ K t' ∧ p t' (.inComponent X c) := by
  classical
  constructor
  · rintro ⟨O, w, -, hO⟩ ⟨X, c, t, t', ⟨h1, h2⟩, h3, h4⟩
    exact ((organizational_atoms w).components X ⟨c, _, (hO t' _ h3).2 h4⟩ _).1 ((hO t _ h1).2 h2)
  intro hno
  choose O hO hE using h
  have law := fun t => organizational_atoms (hO t)
  have ex : ∀ (t : T) (Q : T → Prop), (∃ t', s t' = s t ∧ Q t') ↔ Q t := fun t Q =>
    ⟨fun ⟨_, e, h⟩ => hs e ▸ h, fun h => ⟨t, rfl, h⟩⟩
  let keys := Finset.univ.toList.flatMap K
  have hk : ∀ {t k}, k ∈ K t → k ∈ keys := fun h => List.mem_flatMap.2 ⟨_, by simp, h⟩
  let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
  -- a component label that no reading names
  let L := (keys.map lab).sum + 1
  have hL : ∀ {t X c}, .inComponent X c ∈ K t → c ≠ L := fun {t X c} h => by
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := lab) (hk h))
    exact (Nat.lt_succ_of_le this).ne
  let P : ℕ → Prop := fun X => ∃ c t, .inComponent X c ∈ K t ∧ p t (.inComponent X c)
  let A : Atoms :=
    { constituent := fun X b => ∃ t, s t = b ∧ (O t).atoms.constituent X b
      member := fun X b => ¬ P X ∧ ∃ t, s t = b ∧ (O t).atoms.member X b
      inComponent := fun X c b => P X ∧ ∃ t, s t = b ∧ ((O t).atoms.inComponent X c b ∨
        (¬ ∃ c', (O t).atoms.inComponent X c' b) ∧ (O t).atoms.constituent X b ∧ c = L)
      reaches := fun b X ℓ => ∃ t, s t = b ∧ (O t).atoms.reaches b X ℓ }
  have hA : Organizational A := by
    refine ⟨fun X b => exists_congr fun t => and_congr_right fun _ => (law t).reaches_zero X b,
      fun X b ℓ ⟨t, e, h⟩ => ⟨t, e, (law t).reaches_succ X b ℓ h⟩,
      fun X b ⟨_, t, e, h⟩ => ⟨t, e, (law t).constituent_of_member X b h⟩, ?_, ?_⟩
    · rintro X ⟨_, _, hP, -⟩ b
      refine ⟨fun h => h.1 hP, ?_, ?_⟩
      · rintro ⟨t, e, hc⟩
        by_cases h1 : ∃ c', (O t).atoms.inComponent X c' b
        · exact h1.elim fun c' h1 => ⟨c', hP, t, e, .inl h1⟩
        · exact ⟨L, hP, t, e, .inr ⟨h1, hc, rfl⟩⟩
      · rintro ⟨c, -, t, e, h1 | h1⟩
        · exact ⟨t, e, ((law t).components X ⟨c, b, h1⟩ b).2.2 ⟨c, h1⟩⟩
        · exact ⟨t, e, h1.2.1⟩
    · rintro X b c₁ c₂ c₃ ⟨-, t, e₁, h₁⟩ ⟨-, t₂, e₂, h₂⟩ ⟨-, t₃, e₃, h₃⟩
      obtain rfl := hs (e₁.trans e₂.symm)
      obtain rfl := hs (e₁.trans e₃.symm)
      rcases h₁ with h₁ | ⟨n₁, -, r₁⟩ <;> rcases h₂ with h₂ | ⟨n₂, -, r₂⟩ <;> rcases h₃ with h₃ | ⟨n₃, -, r₃⟩
      · exact (law t).overlap X b _ _ _ h₁ h₂ h₃
      · exact absurd ⟨_, h₁⟩ n₃
      · exact absurd ⟨_, h₁⟩ n₂
      · exact absurd ⟨_, h₁⟩ n₂
      · exact absurd ⟨_, h₂⟩ n₁
      · exact absurd ⟨_, h₂⟩ n₁
      · exact absurd ⟨_, h₃⟩ n₁
      · exact .inl (r₁.trans r₂.symm)
  obtain ⟨O', w, hN, -, ag⟩ := exists_org_agree hA keys (Finset.univ.toList.map s) N
  refine ⟨O', w, hN, fun t k h => (ag k (hk h) (s t) (List.mem_map_of_mem (by simp))).trans
    (Iff.trans ?_ (hE t k h))⟩
  cases k with
  | constituent X => exact ex t fun t' => (O t').atoms.constituent X (s t)
  | reaches X ℓ => exact ex t fun t' => (O t').atoms.reaches (s t) X ℓ
  | member X =>
    refine ⟨fun h' => (ex t fun t' => (O t').atoms.member X (s t)).1 h'.2, fun h' => ⟨?_, t, rfl, h'⟩⟩
    rintro ⟨c, t', h1, h2⟩
    exact hno ⟨X, c, t, t', ⟨h, (hE t _ h).1 h'⟩, h1, h2⟩
  | inComponent X c =>
    refine ⟨?_, fun h' => ⟨⟨c, t, h, (hE t _ h).1 h'⟩, t, rfl, .inl h'⟩⟩
    rintro ⟨-, t', e, h'⟩
    obtain rfl := hs e
    exact h'.resolve_right fun h' => hL h h'.2.2

omit [Fintype T] in
theorem fixed_state_explains (h : ∀ t, ∃ O : Org, O.wellFormed = true ∧ Explains O (s t) (K t) (p t)) (b N : ℕ) :
    ∀ t, ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ Explains O b (K t) (p t) := by
  intro t
  obtain ⟨O, w, hE⟩ := h t
  have law := organizational_atoms w
  have hA : Organizational ⟨fun X _ => O.atoms.constituent X (s t), fun X _ => O.atoms.member X (s t),
      fun X c _ => O.atoms.inComponent X c (s t), fun _ X ℓ => O.atoms.reaches (s t) X ℓ⟩ :=
    ⟨fun X _ => law.reaches_zero X _, fun X _ => law.reaches_succ X _, fun X _ => law.constituent_of_member X _,
      fun X ⟨c, _, h⟩ _ => law.components X ⟨c, _, h⟩ _, fun X _ => law.overlap X _⟩
  obtain ⟨O', w', hN, -, ag⟩ := exists_org_agree hA (K t) [b] N
  refine ⟨O', w', hN, fun k hk => (ag k hk b (by simp)).trans (Iff.trans ?_ (hE k hk))⟩
  cases k <;> rfl

namespace Examples

/-- At date `false` the thing is read to be a member of whole `0`, at date `true` to be in component `0` of it. -/
def key : Bool → Key := fun t => if t then .inComponent 0 0 else .member 0

theorem member_then_component :
    (∀ b, ∃ O : Bool → Org, ∀ t, (O t).wellFormed = true ∧ (O t).atoms.holds (key t) b) ∧
      ∀ (s : Bool → ℕ) (O : Org), O.wellFormed = true → ¬ ∀ t, O.atoms.holds (key t) (s t) := by
  constructor
  · intro b
    have hm : Organizational ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False, fun _ _ _ => True⟩ :=
      ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩
    have hi : Organizational ⟨fun _ _ => True, fun _ _ => False, fun _ c _ => c = 0, fun _ _ _ => True⟩ :=
      ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h.elim,
        fun _ _ _ => ⟨fun h => h, fun _ => ⟨0, rfl⟩, fun _ => trivial⟩,
        fun _ _ _ _ _ h₁ h₂ _ => .inl (h₁.trans h₂.symm)⟩
    obtain ⟨O, w, -, -, h⟩ := exists_org_agree hm [.member 0] [b] 0
    obtain ⟨O', w', -, -, h'⟩ := exists_org_agree hi [.inComponent 0 0] [b] 0
    refine ⟨fun t => if t then O' else O, fun t => ?_⟩
    cases t
    · exact ⟨w, (h _ (List.mem_singleton.2 rfl) b (by simp)).2 trivial⟩
    · exact ⟨w', (h' _ (List.mem_singleton.2 rfl) b (by simp)).2 rfl⟩
  · intro s O w h
    exact ((organizational_atoms w).components 0 ⟨0, _, h true⟩ _).1 (h false)

end Examples

end Cascade.State.Present.UnknownOrganization
