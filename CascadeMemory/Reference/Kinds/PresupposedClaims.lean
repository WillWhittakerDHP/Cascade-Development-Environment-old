import CascadeMemory.Reference.Identity.OrganizationAlgebra
import CascadeMemory.Reference.Kinds.SourcedOrganization
import Mathlib.Data.Fintype.Option

/-!
# Withdrawing what a claim presupposes

Let `L` hold only where `p` does, as "these two parts are connected" holds only where each part is present.  After
the source of `p` is withdrawn, the strict claim `L` stands and keeps `p`.  The conditional claim, that `L` holds if
`p` does, reopens to the cases without `p`, where `L` is inapplicable, and keeps the old cases, so it does not
collapse to inapplicable.  Beforehand the two have one admitted family, so where some case lacks `p` no function of the
family gives both results (`withdraw_presupposed`).  An expansion of a family by supplied meanings depends only on
which meanings were supplied, not on who supplied them, how often or in what order.  Where the family is nonempty, the
expansion is the same whether one supplier or two gave a meaning, and so does not determine what the withdrawal of one
leaves (`no_withdraw_on_expansion`).

Reports of relations among parts add nothing to reports of presence as regards which withdrawals leave an answer
settled.  Whatever the sources claim and whatever law the cases obey, provided some case meets every claim, let each
source report instead that one part is present, and ask whether the sources of the parts present suffice for the
answer: the same withdrawals leave this settled (`presence_reproduces`).  So it is with three reported links, of which
any two make one whole of three parts and one does not (`one_whole_reports`).  The question asked about parts is then a
compound one.  If claims about the presence and state of single parts leave the state of one part determined after the
withdrawal of any one of three sources, they leave it determined after the withdrawal of some two
(`state_two_withdrawals`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.SourcedOrganization

open Cascade.Answer Cascade.Family

variable {M : Type}

theorem withdraw_presupposed {Γ : Set M} {p L : M → Prop} (hL : ∀ m ∈ Γ, L m → p m) :
    restrict (restrict Γ p) L = restrict Γ L ∧
      restrict (restrict Γ p) (fun m => p m → L m) = restrict Γ L ∧
      restrict Γ (fun m => p m → L m) = restrict Γ L ∪ restrict Γ (fun m => ¬ p m) ∧
      ((∃ m ∈ Γ, ¬ p m) → ¬ ∃ W : Set M → Set M, W (restrict (restrict Γ p) L) = restrict Γ L ∧
        W (restrict (restrict Γ p) fun m => p m → L m) = restrict Γ fun m => p m → L m) := by
  have h1 : restrict (restrict Γ p) L = restrict Γ L :=
    Set.ext fun m => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hL m h.1 h.2⟩, h.2⟩⟩
  have h2 : restrict (restrict Γ p) (fun m => p m → L m) = restrict Γ L :=
    Set.ext fun m => ⟨fun h => ⟨h.1.1, h.2 h.1.2⟩, fun h => ⟨⟨h.1, hL m h.1 h.2⟩, fun _ => h.2⟩⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · ext m; simp only [restrict, Set.mem_union, Set.mem_ofPred_eq]; tauto
  · rintro ⟨m, hm, hp⟩ ⟨W, hs, hc⟩
    rw [h1] at hs
    rw [h2, hs] at hc
    exact hp (hL m hm (hc.symm.subset ⟨hm, fun h => absurd h hp⟩).2)

theorem no_withdraw_on_expansion {S X : Type} {Γ : Set M} (hΓ : Γ.Nonempty) (μ : X) {a b : S} (hab : b ≠ a) :
    ¬ ∃ W : Set (M × X) → Set (M × X), ∀ L ∈ [[(a, μ)], [(a, μ), (b, μ)]],
      W (expand Γ fun _ => {ν | ∃ s, (s, ν) ∈ L}) = expand Γ fun _ => {ν | ∃ s ≠ a, (s, ν) ∈ L} := by
  rintro ⟨W, h⟩
  obtain ⟨m, hm⟩ := hΓ
  have h1 := (h [(a, μ), (b, μ)] (by simp)).symm.trans
    ((congrArg W (by simp [exists_or])).trans (h [(a, μ)] (by simp)))
  obtain ⟨-, s, hs, h2⟩ := h1.subset (show (m, μ) ∈ _ from ⟨hm, b, hab, by simp⟩)
  exact hs (by simpa using h2)

theorem presence_reproduces {S A : Type} {Γ : Set M} {C : S → Set M} (q : M → A) (a : A)
    (hne : ∃ m ∈ Γ, ∀ s, m ∈ C s) (D : Set S) :
    Field.Determined {P : Set S | ∀ s ∉ D, s ∈ P} (fun P => ∀ m ∈ Γ, (∀ s ∈ P, m ∈ C s) → q m = a) True ↔
      Field.Determined {m ∈ Γ | ∀ s ∉ D, m ∈ C s} q a := by
  obtain ⟨m, hm, hC⟩ := hne
  exact ⟨fun h => ⟨⟨m, hm, fun s _ => hC s⟩, fun x hx => of_eq_true (h.2 Dᶜ fun _ hs => hs) x hx.1 hx.2⟩,
    fun h => ⟨⟨Set.univ, fun _ _ => trivial⟩, fun P hP =>
      eq_true fun x hx hPx => h.2 x ⟨hx, fun s hs => hPx s (hP s hs)⟩⟩⟩

/-- Source `e` reports the link `e`; the sources in `D` are withdrawn.  Are the three parts one whole? -/
theorem one_whole_reports :
    let fam (D : Set (Fin 3)) : Set Identity.OrganizationAlgebra.Links := {E | ∀ e ∉ D, E e = true}
    let whole := fun E => Identity.OrganizationAlgebra.comp E 0 1 && Identity.OrganizationAlgebra.comp E 0 2
    (∀ i, Field.Determined (fam {i}) whole true) ∧ ∀ i j, Field.Underdetermined (fam {i, j}) whole ↔ i ≠ j := by
  intro fam whole
  have h1 : ∀ i, Field.Determined (fam {i}) whole true := fun i =>
    ⟨⟨fun _ => true, fun _ _ => rfl⟩, by
      simp only [fam, whole, Set.mem_ofPred_eq, Set.mem_singleton_iff]; revert i; decide⟩
  refine ⟨h1, fun i j => ⟨?_, fun hij => ?_⟩⟩
  · rintro h rfl
    exact Field.determined_not_underdetermined (h1 i) (by simpa using h)
  · refine ⟨fun _ => true, fun _ _ => rfl, fun e => decide (e ≠ i ∧ e ≠ j), fun e he => ?_, ?_⟩
    · simpa using he
    · revert i j; decide

theorem state_two_withdrawals (cs : List OClaim) (p : Fin 2) (a) {s : Fin 3 → ℕ} (hs : s.Injective)
    (h : ∀ i, Field.Determined (ofam (owithdraw cs (s i))) (stateQ p) a) :
    ∃ i j, i ≠ j ∧ Field.Determined (ofam (owithdraw (owithdraw cs (s i)) (s j))) (stateQ p) a := by
  by_contra hn
  have hx : ∀ k : Fin 3, ∃ x, OLaw x ∧ (∀ c ∈ cs, (∀ l ≠ k, c.src ≠ s l) → c.holds x) ∧ stateQ p x ≠ a := by
    intro k
    by_contra hk
    push Not at hk
    obtain ⟨y, hy⟩ := (h (k + 1)).1
    refine hn ⟨k + 1, k + 2, by fin_cases k <;> decide, ⟨y, hy.1, fun c hc => hy.2 c (List.mem_of_mem_filter hc)⟩,
      fun x hx => hk x hx.1 fun c hc hl => hx.2 c ?_⟩
    simp [owithdraw, hc, hl (k + 1) (by fin_cases k <;> decide), hl (k + 2) (by fin_cases k <;> decide)]
  choose x hl hc hne using hx
  have pigeon : ∀ (v : Fin 3 → Option Bool) w, (∀ k, v k ≠ w) → ∃ i j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ v j = v k := by
    decide +kernel
  obtain ⟨y₀, hy₀⟩ := (h 0).1
  obtain ⟨i, j, k, hj, hk, hjk, e⟩ := pigeon (fun k => (x k).2 p) (y₀.2 p) fun k hk =>
    hne k (by rw [← (h 0).2 y₀ hy₀]; simp only [stateQ, hk])
  obtain ⟨y, hyl, hy⟩ := (h i).1
  have e1 : (x j).1 p = (x k).1 p := by
    rw [Bool.eq_iff_iff, ← hl j p, ← hl k p, e]
  let z : OCase := (Function.update y.1 p ((x j).1 p), Function.update y.2 p ((x j).2 p))
  refine hne j (Eq.trans ?_ ((h i).2 z ⟨fun r => ?_, fun c hcs => ?_⟩))
  · simp [stateQ, z]
  · by_cases hr : r = p
    · subst hr; simpa [z] using hl j r
    · simpa [z, hr] using hyl r
  · have hci : c ∈ cs ∧ c.src ≠ s i := by simpa [owithdraw] using hcs
    have h3 : ∀ l, l = i ∨ l = j ∨ l = k := by omega
    have key : c.holds (x j) ∨ c.holds (x k) := by
      by_cases hsk : c.src = s k
      · refine .inr (hc k c hci.1 fun l hl h' => hl (hs (h'.symm.trans hsk)))
      · refine .inl (hc j c hci.1 fun l hl h' => ?_)
        rcases h3 l with rfl | rfl | rfl
        exacts [hci.2 h', hl rfl, hsk h']
    have hyc := hy c hcs
    rcases c with ⟨_, r⟩ | ⟨_, _ | _, r, v⟩ <;> by_cases hr : r = p <;>
      first | (subst hr; simpa [OClaim.holds, z, e, e1] using key) | simpa [OClaim.holds, z, hr] using hyc

end Cascade.Reference.Kinds.SourcedOrganization
