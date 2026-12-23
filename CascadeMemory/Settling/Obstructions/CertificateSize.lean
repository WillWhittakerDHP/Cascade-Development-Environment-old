import CascadeMemory.Settling.Obstructions.AccessClasses

/-!
# How many responses bound the certificates of a demand

A situation with few acceptable responses lies only in small obstructions, and at most `d` acceptable responses for every
situation give witness size at most `d + 1`; `AllBut` attains both.  So among `n` situations with at most `d` acceptable
responses each there are at most `∑ j ≤ d + 1, n.choose j` obstructions, polynomially many for fixed `d`, and checking
the sets of at most `d + 1` situations lists them.  The maximal resolving states are the maximal response
fibres, so there are at most as many of them as responses.  The number of obstructions has no bound in the number of
responses, their multiplicity and the witness size (`encard_ne_le_encard_obstructions`).  When different situations
have different response sets, the number of responses does bound it, and the least bound is known
(`encard_obstructions_le`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions.AccessWitness

open _root_.Inquiry.Resolution _root_.Organization.Incidence Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome
open Function (Injective)

variable {X Y : Type} {R : X → Y → Prop}

theorem exists_small_unresolved {Γ : Set X} {x : X} (hΓ : Γ ∉ mentionSome R) (hx : x ∈ Γ) :
    ∃ T ⊆ Γ, x ∈ T ∧ T ∉ mentionSome R ∧ T.encard ≤ (wholesOf R x).encard + 1 := by
  have h (y : Y) : ∃ z ∈ Γ, ¬ R z y := by
    by_contra hy; push Not at hy; exact hΓ ⟨y, hy⟩
  choose f hf hR using h
  refine ⟨insert x (f '' wholesOf R x), Set.insert_subset hx (Set.image_subset_iff.2 fun y _ => hf y), .inl rfl, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact hR y (hy _ (.inr ⟨y, hy x (.inl rfl), rfl⟩))
  · exact (Set.encard_insert_le _ _).trans (by gcongr; exact Set.encard_image_le _ _)

theorem encard_obstruction_le {S : Set X} {x : X} (hS : IsObstruction (mentionSome R) S) (hx : x ∈ S) :
    S.encard ≤ (wholesOf R x).encard + 1 := by
  obtain ⟨T, hTS, -, hT, hk⟩ := exists_small_unresolved hS.1 hx
  obtain rfl | h := hTS.eq_or_ssubset
  exacts [hk, (hT (hS.2 T h)).elim]

theorem kWitnessed_of_encard_le {d : ℕ} (hd : ∀ x, (wholesOf R x).encard ≤ d) :
    KWitnessed (d + 1) (mentionSome R) := by
  intro Γ h
  by_contra hΓ
  obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
  · exact hΓ (h ∅ subset_rfl (by simp))
  obtain ⟨T, hTΓ, -, hT, hk⟩ := exists_small_unresolved hΓ hx
  exact hT (h T hTΓ (hk.trans (by push_cast; gcongr; exact hd x)))

theorem encard_wholesOf_allBut {n : ℕ} (x : Fin n) : (wholesOf AllBut x).encard + 1 = n := by
  have : wholesOf AllBut x = {x}ᶜ := rfl
  rw [this, ← Set.encard_singleton x, add_comm, Set.encard_add_encard_compl]
  simp

theorem maximal_mem_mentionSome_iff (S : Set X) :
    Maximal (· ∈ mentionSome R) S ↔ Maximal (· ∈ Set.range (fib R)) S := by
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    have e : S = fib R y := Set.Subset.antisymm hy (h ⟨y, fun _ hx => hx⟩ hy)
    exact ⟨⟨y, e.symm⟩, by rintro _ ⟨z, rfl⟩ hz; exact h ⟨z, fun _ hx => hx⟩ hz⟩
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact ⟨⟨y, fun _ hx => hx⟩, fun T ⟨z, hz⟩ hT x hx => h ⟨z, rfl⟩ (fun _ hy => hz _ (hT hy)) (hz x hx)⟩

theorem encard_maximal_mentionSome_le (R : X → Y → Prop) :
    {S | Maximal (· ∈ mentionSome R) S}.encard ≤ ENat.card Y :=
  calc _ ≤ (Set.range (fib R)).encard := Set.encard_le_encard fun S hS => ((maximal_mem_mentionSome_iff S).1 hS).1
    _ ≤ _ := by rw [← Set.image_univ, ← Set.encard_univ]; exact Set.encard_image_le _ _

/-- With one acceptable response for each situation the witness size is at most 2.  Many situations can still differ from
`x₀`: with two responses when `q` is not injective, and with pairwise different response sets when it is. -/
theorem encard_ne_le_encard_obstructions (q : X → Y) (x₀ : X) :
    {x | q x ≠ q x₀}.encard ≤ {S | IsObstruction (partIssue q) S}.encard := by
  have : Nonempty Y := ⟨q x₀⟩
  refine Set.encard_le_encard_of_injOn (f := fun x => {x, x₀})
    (fun x hx => (partIssue_obstruction_iff q _).2 ⟨x, x₀, hx, rfl⟩) fun x hx z _ h => ?_
  have hxz : x ∈ ({z, x₀} : Set X) := (Set.ext_iff.1 h x).1 (.inl rfl)
  exact hxz.resolve_right fun e => hx (congrArg q e)

/-- The bound is the number of minimal families of sets of responses with no common member; taking complements, it is the
number of minimal covers of `Y` by subsets of `Y` (1 and 2 when `Y` has one and two elements).  It is finite when `Y` is,
and is attained by the demand whose situations are all the sets of responses.  The response fibres of that demand are
pairwise incomparable, so it also has exactly as many maximal resolving states as there are responses and attains
`encard_maximal_mentionSome_le`.  The least bound on obstructions and maximal resolving states together is therefore that
number of covers plus the number of responses. -/
theorem encard_obstructions_le (hR : Injective (wholesOf R)) :
    {S | IsObstruction (mentionSome R) S}.encard ≤
      {F | IsObstruction (mentionSome fun (B : Set Y) y => y ∈ B) F}.encard :=
  Set.encard_le_encard_of_injOn (f := (wholesOf R '' ·)) (fun S hS => (isObstruction_image_iff hR S).2 hS)
    hR.image_injective.injOn

end Cascade.Settling.Obstructions.AccessWitness
