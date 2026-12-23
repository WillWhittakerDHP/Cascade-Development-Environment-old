import CascadeMemory.Withdrawal.Examples.ShowerStain

/-!
# Withdrawal · the shower and the stain: what stays open, and changes of the model

First, the model of `ShowerStain`: its three supports against an immediate leak are disjoint, so no single
premise is essential; no premise set excludes "no leak" or a leak only under load; and the minimal resolving
sets of the cross-off demand are the three supports (`grounds_crossOff_iff`).  Those sets do not show that
`{dryNextDay}` alone carries the response "cross off slow": it is one of the three, and also the only support
against a slow leak (`supports_slow_iff`, `crossOff_iff`).

Then the model is changed.  A dry reading excludes an answer when the reading is bound to respond to that
answer under conditions that are also on record (`dry_excludes_iff`).  Weakening a detection law, adding a
loaded test, giving the meter a threshold and admitting other sources are instances.  None of them is a
withdrawal: a withdrawal removes premises and keeps the situations, the answers and what each premise says,
so the withdrawal criteria do not compare a model with its variant.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Examples.ShowerStain
open Cascade.Support

theorem supports_immediate_disjoint {S T : Set Prem} (hS : Sup .immediate S) (hT : Sup .immediate T)
    (h : S ≠ T) : Disjoint S T := by
  rw [supports_immediate_iff] at hS hT
  rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;>
    first | exact absurd rfl h | simp [Set.disjoint_left]

theorem not_essential_immediate (p : Prem) :
    ¬ Essential {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak .immediate a = true}
      {p | p ∈ catalogue} p := fun h => by
  have h₁ := h.mem_support support_meter
  have h₂ := h.mem_support support_nextDay
  cases p <;> simp at h₁ h₂

theorem report_excludes_nothing (l : Leak) : ¬ Ex l {Prem.report} := fun h =>
  h ⟨l, false, true, true⟩ ⟨by cases l <;> decide, by rintro _ rfl; cases l <;> rfl⟩ (by simp [isLeak])

theorem none_loadOnly_open {l : Leak} (hl : l = .none ∨ l = .loadOnly) :
    (∀ p, prem p ⟨l, true, true, true⟩ = true) ∧ ∀ S, ¬ Ex l S := by
  have h : ∀ p, prem p ⟨l, true, true, true⟩ = true := by
    rcases hl with rfl | rfl <;> intro p <;> cases p <;> rfl
  exact ⟨h, fun S hS => hS _ ⟨by cases l <;> decide, fun p _ => h p⟩ (by simp [isLeak])⟩

theorem resolving_crossOff_iff (S : Set Prem) :
    S ∈ Resolving crossOff {m | m ∈ all} (fun p m => prem p m = true) ↔ Ex .immediate S := by
  refine ⟨fun ⟨l, h⟩ => ?_, fun h => ⟨_, (crossOff_iff _ S).2 h⟩⟩
  rw [crossOff_iff] at h
  cases l
  · exact absurd h ((none_loadOnly_open (.inl rfl)).2 S)
  · exact h
  · exact absurd h ((none_loadOnly_open (.inr rfl)).2 S)
  · exact (excludes_immediate_iff S).2 (.inr (.inr (by simpa using (excludes_slow_iff S).1 h)))

theorem grounds_crossOff_iff (S : Set Prem) :
    S ∈ Grounds (Resolving crossOff {m | m ∈ all} (fun p m => prem p m = true)) {p | p ∈ catalogue} ↔
      Sup .immediate S := by
  simp only [Grounds, IsGround, Set.mem_ofPred_eq, resolving_crossOff_iff, IsSupport]

/-! ## Changing the model -/

section Dry
variable {I C A : Type} (needs : I → Set C) (responds : I → A → Prop)

/-- Premises about readings that may respond to an answer.  `inr c`: condition `c` holds.  `inl i`: reading
`i` is dry, where `i` is wet iff it responds to the answer and all the conditions it needs hold. -/
def dryPrem : I ⊕ C → A × (C → Prop) → Prop
  | .inl i, m => ¬ (responds i m.1 ∧ ∀ c ∈ needs i, m.2 c)
  | .inr c, m => m.2 c

/-- The premises `S` exclude the answers `X`. -/
abbrev DryExcludes (X : Set A) (S : Set (I ⊕ C)) : Prop :=
  Excludes Set.univ (dryPrem needs responds) Prod.fst X S

/-- The dry reading `i` together with the conditions it needs. -/
def dryGround (i : I) : Set (I ⊕ C) := insert (.inl i) (.inr '' needs i)

variable {needs responds}

theorem dry_excludes_iff {X : Set A} {a : A} (ha : a ∈ X)
    (hle : ∀ b ∈ X, ∀ i, responds i a → responds i b) (S : Set (I ⊕ C)) :
    DryExcludes needs responds X S ↔ ∃ i, responds i a ∧ dryGround needs i ⊆ S := by
  simp only [dryGround, Set.insert_subset_iff, Set.image_subset_iff]
  constructor
  · intro h
    by_contra hn
    refine h (a, fun c => .inr c ∈ S) ⟨trivial, ?_⟩ ha
    rintro (i | c) hp
    · exact fun hi => hn ⟨i, hi.1, hp, hi.2⟩
    · exact hp
  · rintro ⟨i, hi, hS, hc⟩ m hm hX
    exact hm.2 _ hS ⟨hle _ hX i hi, fun c h => hm.2 _ (hc h)⟩

end Dry

/-- The readings: fresh moisture seen in the test, the meter, the next-day check, and moisture seen in a
comparable test with weight on the base (whose own conditions are taken for granted). -/
inductive Reading | seen | meter | nextDay | loaded

/-- What a dry reading may need: the area watched, moisture there visible, the meter sensitive. -/
inductive Condition | watched | visible | sensitive

/-- The conditions under which each reading responds. -/
def needs : Reading → Set Condition
  | .seen => {.watched, .visible}
  | .meter => {.sensitive}
  | _ => ∅

/-- The leaks whose moisture each reading is there to detect. -/
def detects : Reading → Leak → Prop
  | .nextDay, l => l = .immediate ∨ l = .slow
  | .loaded, l => l = .immediate ∨ l = .loadOnly
  | _, l => l = .immediate

/-- Only the readings in `G` are guaranteed to respond to what they detect; any other responds in some
situations (those with `i ∈ x.2`) and not in others.  For `G = {seen, meter, nextDay}` and an immediate leak
the condition is that of `excludes_immediate_iff`; `loaded ∈ G` adds the loaded test. -/
theorem guaranteed_excludes_iff (G : Set Reading) (l : Leak) (S : Set (Reading ⊕ Condition)) :
    DryExcludes needs (fun i (x : Leak × Set Reading) => detects i x.1 ∧ (i ∈ G ∨ i ∈ x.2)) {x | x.1 = l} S ↔
      ∃ i ∈ G, detects i l ∧ dryGround needs i ⊆ S := by
  rw [dry_excludes_iff (a := (l, ∅)) rfl (by rintro ⟨_, f⟩ rfl i ⟨h, h' | h'⟩; exacts [⟨h, .inl h'⟩, h'.elim])]
  simp [and_assoc, and_left_comm]

/-- The quantity is small or large (`x.2 = true`) and the meter responds only to a large one.  The meter's
support then bears on a large immediate leak and no longer on an immediate leak. -/
theorem threshold_excludes_iff (S : Set (Reading ⊕ Condition)) :
    let responds := fun i (x : Leak × Bool) => detects i x.1 ∧ (i = .meter → x.2 = true)
    (DryExcludes needs responds {x | x.1 = .immediate} S ↔
        ∃ i ≠ .meter, detects i .immediate ∧ dryGround needs i ⊆ S) ∧
      (DryExcludes needs responds {(.immediate, true)} S ↔
        ∃ i, detects i .immediate ∧ dryGround needs i ⊆ S) := by
  intro responds
  constructor
  · rw [dry_excludes_iff (a := (.immediate, false)) rfl
      (by rintro ⟨_, b⟩ rfl i ⟨h, h'⟩; exact ⟨h, fun e => absurd (h' e) (by decide)⟩)]
    simp [responds, and_assoc, and_left_comm]
  · rw [dry_excludes_iff (a := (.immediate, true)) rfl (by rintro _ rfl i h; exact h)]
    simp [responds]

/-- Other sources, in any combination `b : B`, may wet the readings too; `b₀` is their absence.  What
excludes a leak of this shower is unchanged. -/
theorem otherSources_excludes_iff {B : Type} (wets : Reading → B → Prop) {b₀ : B} (h₀ : ∀ i, ¬ wets i b₀)
    (l : Leak) (S : Set (Reading ⊕ Condition)) :
    DryExcludes needs (fun i (x : Leak × B) => detects i x.1 ∨ wets i x.2) {x | x.1 = l} S ↔
      DryExcludes needs detects {l} S := by
  rw [dry_excludes_iff (a := (l, b₀)) rfl (by rintro ⟨_, b⟩ rfl i h; exact .inl (h.resolve_right (h₀ i))),
    dry_excludes_iff (a := l) rfl (by rintro _ rfl i h; exact h)]
  simp [h₀]

end Cascade.Withdrawal.Examples.ShowerStain
