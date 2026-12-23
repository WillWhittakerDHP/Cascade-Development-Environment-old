import CascadeMemory.Inquiry.Revision.Acts
import Cascade.Observation
import Cascade.Agreement
import CascadeMemory.Sufficiency.Descent.RepeatedChanges
import CascadeMemory.Observation.Recovery.Exactness

/-!
# What must be kept for a declared class of later questions

**1. The canonical record.**  The view `Cascade.Agreement.view ask` of a question language `ask : Q → S → O` is every
answer in the class.  A summary resolves it iff it resolves every question (`resolves_view_iff`), and it is the coarsest
summary that does (`view_coarsest`).

**2. Future answers.**  `Fut act obs Ω` relates two states with the same answers after all words from `Ω`.  It is the
kernel of the map `futMap` (`futMap_eq_iff`), which is the canonical record with the admissible words as questions
(`futMap_eq_view`).  With every operation allowed it is the kernel of `Cascade.Observation.Recovery.Exactness.fut`
(`fut_eq_iff_fut_univ`).

**3. Updating.**  Every admissible operation respects future equivalence (`fut_respects`), so the canonical record
updates itself by a function of the record alone (`futMap_descends`).  On a family closed under the operations, every
exactly self-updating summary that answers the present question refines it (`refines_futMap`; with every operation
allowed, `Cascade.Observation.Recovery.Exactness.refines_fut`), as in Nerode's theorem.

**4. Mixtures of operation classes.**  Future equivalence for `Ω₁ ∪ Ω₂` is the meet of the two separate equivalences iff
every operation of either class preserves that meet (`fut_union_iff`).  If every `Ω₂` operation commutes with every
`Ω₁` operation and respects the kernel of the present answer, future equivalence for `Ω₁` alone suffices
(`fut_union_of_commute`).  In general two states can agree for each class separately and differ for the union
(`Examples.MixedOperationClasses.separate_not_joint`), and a summary can suffice for one class and not for the union
(`Examples.MixedOperationClasses.summary_separate_not_joint`).

Operations are deterministic and total, `act : S → Op → S`.  Relational operations act in this way on sets of states
(`relational_record`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Cascade.Observation
open Cascade.Agreement (view)
open Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_act fut_mono)

/-! ## 1. Retention for a declared class of questions -/

section Class
variable {S Q O T : Type}

theorem resolves_view_iff {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Resolves Γ σ (view ask) ↔ ∀ q, Resolves Γ σ (ask q) := by
  constructor
  · intro h q m hm m' hm' he
    exact congrFun (h m hm m' hm' he) q
  · intro h m hm m' hm' he
    funext q
    exact h q m hm m' hm' he

theorem view_coarsest {Γ : Set S} {ask : Q → S → O} {σ : S → T} :
    Restates Γ σ (view ask) ↔
      (∀ q, Resolves Γ σ (ask q)) ∧
        ∀ (T' : Type) (σ' : S → T'), (∀ q, Resolves Γ σ' (ask q)) → Resolves Γ σ' σ := by
  rw [restates_iff_coarsest]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨resolves_view_iff.1 h₁, fun T' σ' h => h₂ T' σ' (resolves_view_iff.2 h)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨resolves_view_iff.2 h₁, fun T' σ' h => h₂ T' σ' (resolves_view_iff.1 h)⟩

theorem resolves_view_comap {Q' : Type} {Γ : Set S} {ask : Q → S → O} (f : Q' → Q) {σ : S → T}
    (h : Resolves Γ σ (view ask)) : Resolves Γ σ (view fun q' => ask (f q')) :=
  resolves_view_iff.2 fun q' => resolves_view_iff.1 h (f q')

end Class

/-! ## 2. The future-answer map and future equivalence -/

open Observation.Recovery.Exactness (fut)

section Future
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

theorem fut_eq_iff_fut_univ (U : Op → S → S) (q : S → O) (s s' : S) :
    fut q U s = fut q U s' ↔ Fut (fun s o => U o s) q Set.univ s s' := by
  constructor
  · intro h w _
    exact congrFun h w
  · intro h
    funext w
    exact h w fun _ _ => trivial

/-- Admissible operation words of a class `Ω`. -/
abbrev Words (Ω : Set Op) := {w : List Op // ∀ o ∈ w, o ∈ Ω}

/-- **The scoped future-answer map**: the answer after every admissible word. -/
def futMap (act : S → Op → S) (obs : S → O) (Ω : Set Op) (s : S) : Words Ω → O :=
  fun w => obs (runOps act s w.1)

theorem futMap_eq_view (Ω : Set Op) :
    futMap act obs Ω = view (fun (w : Words Ω) s => obs (runOps act s w.1)) := rfl

theorem futMap_eq_iff {Ω : Set Op} {s s' : S} :
    futMap act obs Ω s = futMap act obs Ω s' ↔ Fut act obs Ω s s' := by
  constructor
  · intro h w hw; exact congrFun h ⟨w, hw⟩
  · intro h; funext w; exact h w.1 w.2

theorem futMap_resolves_obs (Γ : Set S) (Ω : Set Op) : Resolves Γ (futMap act obs Ω) obs :=
  fun _ _ _ _ h => fut_obs (futMap_eq_iff.1 h)

theorem futMap_succ (Γ : Set S) {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    Resolves Γ (futMap act obs Ω) (futMap act obs Ω ∘ fun s => act s o) :=
  fun _ _ _ _ h => futMap_eq_iff.2 (fut_act (futMap_eq_iff.1 h) ho)

/-- The word language whose agreement is future equivalence. -/
def wordLang (act : S → Op → S) (obs : S → O) (Ω : Set Op) : Words Ω → S → O :=
  fun w s => obs (runOps act s w.1)

theorem agree_words_iff_fut {Ω : Set Op} {s s' : S} :
    Cascade.Agreement.Agree (wordLang act obs Ω) s s' ↔ Fut act obs Ω s s' :=
  ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w.1 w.2⟩

theorem fut_respects {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    Cascade.Agreement.Respects (wordLang act obs Ω) (fun s => act s o) := fun _ _ h =>
  agree_words_iff_fut.2 (fut_act (agree_words_iff_fut.1 h) ho)

theorem futMap_descends {Ω : Set Op} {o : Op} (ho : o ∈ Ω) :
    ∃ F : (Words Ω → O) → (Words Ω → O), ∀ s,
      Cascade.Agreement.view (wordLang act obs Ω) (act s o) =
        F (Cascade.Agreement.view (wordLang act obs Ω) s) :=
  (Cascade.Agreement.respects_iff_descends _ _).1 (fut_respects ho)

theorem refines_futMap {Γ : Set S} {Ω : Set Op} {T : Type} {σ : S → T}
    (hclosed : ∀ o ∈ Ω, ∀ s ∈ Γ, act s o ∈ Γ) (hq : Resolves Γ σ obs)
    (hself : ∀ o ∈ Ω, Resolves Γ σ (σ ∘ fun s => act s o)) :
    Resolves Γ σ (futMap act obs Ω) := by
  intro s hs s' hs' he
  apply futMap_eq_iff.2
  refine le_fut (fun s s' => s ∈ Γ ∧ s' ∈ Γ ∧ σ s = σ s') (fun s s' ⟨h1, h2, h3⟩ => hq s h1 s' h2 h3)
    (fun s s' o ho ⟨h1, h2, h3⟩ => ⟨hclosed o ho s h1, hclosed o ho s' h2, hself o ho s h1 s' h2 h3⟩)
    ⟨hs, hs', he⟩

theorem _root_.Cascade.Observation.Recovery.Exactness.refines_fut {I : Type} {𝓕 : Set I} {q : I → S} {U : O → I → I}
    {T : Type} {σ : I → T} (hclosed : ∀ y, ∀ Γ ∈ 𝓕, U y Γ ∈ 𝓕) (hq : Resolves 𝓕 σ q)
    (hself : ∀ y, Resolves 𝓕 σ (σ ∘ U y)) : Resolves 𝓕 σ (fut q U) := fun Γ hΓ Γ' hΓ' h =>
  (fut_eq_iff_fut_univ U q Γ Γ').2 (futMap_eq_iff.1 (refines_futMap (act := fun Γ y => U y Γ) (Ω := Set.univ)
    (fun y _ => hclosed y) hq (fun y _ => hself y) Γ hΓ Γ' hΓ' h))

end Future

/-! ## 4. Mixtures of operation classes -/

section Mixture
variable {S Op O : Type} {act : S → Op → S} {obs : S → O}

theorem fut_union_iff {Ω₁ Ω₂ : Set Op} :
    (∀ s s', Fut act obs (Ω₁ ∪ Ω₂) s s' ↔ Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s') ↔
      ∀ s s' o, o ∈ Ω₁ ∪ Ω₂ → Fut act obs Ω₁ s s' → Fut act obs Ω₂ s s' →
        Fut act obs Ω₁ (act s o) (act s' o) ∧ Fut act obs Ω₂ (act s o) (act s' o) := by
  constructor
  · intro h s s' o ho h₁ h₂
    exact (h _ _).1 (fut_act ((h s s').2 ⟨h₁, h₂⟩) ho)
  · intro h s s'
    refine ⟨fun hu => ⟨fut_mono Set.subset_union_left hu, fut_mono Set.subset_union_right hu⟩,
      fun ⟨h₁, h₂⟩ => ?_⟩
    exact le_fut (fun s s' => Fut act obs Ω₁ s s' ∧ Fut act obs Ω₂ s s')
      (fun s s' hr => fut_obs hr.1) (fun s s' o ho hr => h s s' o ho hr.1 hr.2) ⟨h₁, h₂⟩

theorem fut_union_of_cross {Ω₁ Ω₂ : Set Op}
    (h₁₂ : ∀ o ∈ Ω₁, ∀ s s', Fut act obs Ω₂ s s' → Fut act obs Ω₂ (act s o) (act s' o))
    (h₂₁ : ∀ o ∈ Ω₂, ∀ s s', Fut act obs Ω₁ s s' → Fut act obs Ω₁ (act s o) (act s' o))
    {s s' : S} (h₁ : Fut act obs Ω₁ s s') (h₂ : Fut act obs Ω₂ s s') :
    Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  refine ((fut_union_iff (act := act) (obs := obs) (Ω₁ := Ω₁) (Ω₂ := Ω₂)).2 ?_ s s').2 ⟨h₁, h₂⟩
  rintro s s' o (ho | ho) hs₁ hs₂
  · exact ⟨fut_act hs₁ ho, h₁₂ o ho s s' hs₂⟩
  · exact ⟨h₂₁ o ho s s' hs₁, fut_act hs₂ ho⟩

theorem runOps_commute {Ω₁ : Set Op} {b : Op}
    (hc : ∀ a ∈ Ω₁, ∀ x, act (act x a) b = act (act x b) a) :
    ∀ (u : List Op), (∀ a ∈ u, a ∈ Ω₁) → ∀ x, runOps act (act x b) u = act (runOps act x u) b := by
  intro u
  induction u with
  | nil => intro _ x; rfl
  | cons a u ih =>
    intro hu x
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    simp only [runOps, List.foldl_cons] at ih ⊢
    rw [← hc a hu.1 x]
    exact ih hu.2 (act x a)

theorem fut_union_of_commute {Ω₁ Ω₂ : Set Op}
    (hc : ∀ a ∈ Ω₁, ∀ b ∈ Ω₂, ∀ x, act (act x a) b = act (act x b) a)
    (hk : ∀ b ∈ Ω₂, ∀ x y, obs x = obs y → obs (act x b) = obs (act y b))
    {s s' : S} (h : Fut act obs Ω₁ s s') : Fut act obs (Ω₁ ∪ Ω₂) s s' := by
  refine le_fut (Fut act obs Ω₁) (fun x y hxy => fut_obs hxy) ?_ h
  rintro x y o (ho | ho) hxy
  · exact fut_act hxy ho
  · intro u hu
    have hcu := runOps_commute (act := act) (Ω₁ := Ω₁) (b := o) (fun a ha x => hc a ha o ho x) u hu
    rw [hcu x, hcu y]
    exact hk o ho _ _ (hxy u hu)

end Mixture

namespace Examples.MixedOperationClasses

/-- Two classes of operation, `true` and `false`, on one carrier. -/
def act : Fin 5 → Bool → Fin 5
  | 0, true => 2 | 1, true => 3 | 2, true => 2 | 3, true => 3 | 4, true => 4
  | 0, false => 0 | 1, false => 1 | 2, false => 4 | 3, false => 3 | 4, false => 4

def obs : Fin 5 → Bool := fun s => decide (s = 4)

theorem fut_a : Fut act obs {true} 0 1 := by
  refine le_fut (fun s s' => (s = 0 ∧ s' = 1) ∨ (s = 2 ∧ s' = 3) ∨ s = s') ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · intro s s' h; revert s s'; decide
  · intro s s' o ho h
    rw [Set.mem_singleton_iff] at ho; subst ho
    revert s s'; decide

theorem fut_b : Fut act obs {false} 0 1 := by
  refine le_fut (fun s s' => (s = 0 ∧ s' = 1) ∨ s = s') ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
  · intro s s' h; revert s s'; decide
  · intro s s' o ho h
    rw [Set.mem_singleton_iff] at ho; subst ho
    revert s s'; decide

theorem not_fut_ab : ¬ Fut act obs ({true} ∪ {false}) 0 1 := by
  intro h
  have := h [true, false] (by simp)
  simp [runOps, act, obs] at this

theorem separate_not_joint :
    Fut act obs {true} 0 1 ∧ Fut act obs {false} 0 1 ∧ ¬ Fut act obs ({true} ∪ {false}) 0 1 :=
  ⟨fut_a, fut_b, not_fut_ab⟩

/-- The summary that forgets the difference between `0` and `1` and between `2` and `3`. -/
def κ : Fin 5 → Fin 3 := fun s => if s.val ≤ 1 then 0 else if s.val ≤ 3 then 1 else 2

theorem summary_separate_not_joint :
    (∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({true} : Set Bool)) →
        obs (runOps act s w) = r (κ s) w) ∧
      ¬ (∃ r : Fin 3 → List Bool → Bool, ∀ s w, (∀ o ∈ w, o ∈ ({true} ∪ {false} : Set Bool)) →
        obs (runOps act s w) = r (κ s) w) := by
  constructor
  · rw [summary_suffices_iff]
    intro s s' hk
    refine le_fut (fun s s' => κ s = κ s') ?_ ?_ hk
    · intro s s' h; revert s s'; decide
    · intro s s' o ho h
      rw [Set.mem_singleton_iff] at ho; subst ho
      revert s s'; decide
  · rw [summary_suffices_iff]
    intro h
    exact not_fut_ab (h 0 1 rfl)

end Examples.MixedOperationClasses

end Cascade.Observation.Retention
