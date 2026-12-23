import CascadeMemory.Reference.Identity.TokenBudget
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Which questions survive a merge, and what undoing it takes

A renaming `ρ` that fixes its own values rewrites a record.  With finitely many handles and kinds, a question about
handles keeps its field for every record and accepted set whose cases all encode `ρ` exactly when no case answers it
differently after being read through `ρ` (`survives_rewriting_iff`).  In the worked inquiry the question about the
replaced handle is lost (`replaced_handle_open`).

Accepting a report that `α` and `β` are one subject adds to the record instead of rewriting it.  Again with finitely
many handles and kinds, a question keeps its field under this for every record silent about `β` exactly when its
answer in any case is still its answer once `β` is redirected to the subject of `α`, for some choice of the values at
`β` of the kinds that belong to the handle and not to its subject (`survives_acceptance_iff`).  If every kind belongs
to the subject, this says that the question is invariant under the redirection.  Records that mention `β`, or cases
constrained beforehand, can lose answers that this condition protects (`field_organization` computes the loss for
constrained organizations).

The counterpart for merging the bearers themselves, rather than renaming handles in a record, is
`BearerAccounts.merge_invariant_iff`: the formulas that keep their value under every redirection of referents to
bearers of the same profile are, up to equivalence, those without `refIs` and `coref`.

To recompute the family after any withdrawals, a summary of the record must determine what each source by itself
admits, and that is enough (`recoverable_iff`).  No particular representation is needed: a table of what each source
admits does, and so do the original claims with their sources and handles.  The rewritten claims do not, even if the
identification is kept beside them as a revisable link with its own source and accepted status, and the accepted family
is kept too (`link_not_enough`).  So one sufficient design for an identification that can be withdrawn is a sourced
claim (`Claim.same`) in a record that is not rewritten.  A split that gave some claims about a handle a new one is
undone by `mergeQ` along the map from the new handles to the old, which is then all that has to be kept.

Which retained descriptions are minimal, for any identification and any class of corrected answers, is
`Cascade.Withdrawal.Records.Correction.maximal_supports_iff`.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

open Cascade.Answer

variable {S H K A : Type} {sub : K → Bool}

theorem view_eq_of_claims {c d : Case H K} (h : ∀ κ, satD sub d κ → satD sub c κ) : view sub c = view sub d := by
  simp only [view, Flags.mk.injEq]
  refine ⟨funext₂ fun x y => decide_eq_decide.2 ⟨fun e => ?_, h (.same x y)⟩, funext₂ fun k x => h (.attr x k _) rfl⟩
  by_contra hne
  exact h (.apart x y) hne e

theorem finite_claim [Finite H] [Finite K] : Finite (Claim H K) :=
  Finite.of_injective
    (fun | .attr h k b => Sum.inl (h, k, b) | .same h h' => .inr (.inl (h, h')) | .apart h h' => .inr (.inr (h, h')) :
      Claim H K → (H × K × Bool) ⊕ (H × H) ⊕ (H × H)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp)

theorem survives_rewriting_iff [Finite H] [Finite K] [Nonempty S] {ρ : H → H} (hρ : ∀ h, ρ (ρ h) = ρ h)
    (q : Flags H K → A) :
    (∀ (Q : List (Entry S H K)) (acc : Set S), (∀ c ∈ famD sub Q acc, Encodes sub ρ c) →
      Field (famD sub Q acc) (q ∘ view sub) = Field (famD sub (mergeQ ρ Q) acc) (q ∘ view sub)) ↔
      ∀ c : Case H K, q (view sub (precomp ρ c)) = q (view sub c) := by
  refine ⟨fun hq c => ?_, fun hq Q acc hid => merge_conservative ρ Q acc hid _ hq⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  have := finite_claim (H := H) (K := K)
  -- the record of everything true when `c` is read through the renaming
  let Q : List (Entry S H K) := (Set.toFinite {κ | satD sub (precomp ρ c) κ}).toFinset.toList.map (⟨s, ·⟩)
  have hQ : ∀ d, d ∈ famD sub Q {s} ↔ ∀ κ, satD sub (precomp ρ c) κ → satD sub d κ := by simp [mem_famD, Q]
  have hv := fun d hd => view_eq_of_claims ((hQ d).1 hd)
  have key := hq Q {s} fun d hd h => ⟨(hQ d).1 hd (.same (ρ h) h) (congrArg c.σ (hρ h)), fun k hk => ?_⟩
  · have hc : q (view sub c) ∈ Field (famD sub (mergeQ ρ Q) {s}) (q ∘ view sub) :=
      ⟨c, by rw [TokenBudget.merged_family_preimage]; exact (hQ _).2 fun _ => id, rfl⟩
    obtain ⟨d, hd, e⟩ := key ▸ hc
    exact (congrArg q (hv d hd)).symm.trans e
  · have := fun x => congrFun₂ (congrArg Flags.val (hv d hd)) k x
    simp only [view, Case.at, hk, precomp, Bool.false_eq_true, if_false] at this
    rw [this, this, hρ]

theorem survives_acceptance_iff [Finite H] [Finite K] [Nonempty S] [DecidableEq H] {α β : H} (hαβ : α ≠ β)
    (q : Flags H K → A) :
    (∀ (Q : List (Entry S H K)) (acc : Set S) (s : S), (∀ e ∈ Q, ¬ e.claim.mentions β) →
      Field (famD sub (Q ++ [⟨s, .same α β⟩]) acc) (q ∘ view sub) = Field (famD sub Q acc) (q ∘ view sub)) ↔
      ∀ c : Case H K, ∃ w : K → Bool,
        q (view sub ⟨Function.update c.σ β (c.σ α), c.v, fun k => Function.update (c.u k) β (w k)⟩) =
          q (view sub c) := by
  have off : ∀ (c : Case H K) (w : K → Bool) (κ : Claim H K), ¬ κ.mentions β →
      (satD sub ⟨Function.update c.σ β (c.σ α), c.v, fun k => Function.update (c.u k) β (w k)⟩ κ ↔ satD sub c κ) := by
    rintro c w (_ | _ | _) h <;> simp_all [Claim.mentions, satD, Case.at]
  constructor
  · intro hq c
    obtain ⟨s⟩ := ‹Nonempty S›
    have := finite_claim (H := H) (K := K)
    -- the record of everything true of `c` that is not about `β`
    let Q : List (Entry S H K) := (Set.toFinite {κ | satD sub c κ ∧ ¬ κ.mentions β}).toFinset.toList.map (⟨s, ·⟩)
    have hQ : ∀ d, d ∈ famD sub Q {s} ↔ ∀ κ, satD sub c κ → ¬ κ.mentions β → satD sub d κ := by
      simp only [mem_famD, Q, List.forall_mem_map]
      simp
    obtain ⟨d, hd, e⟩ : q (view sub c) ∈ Field (famD sub (Q ++ [⟨s, .same α β⟩]) {s}) (q ∘ view sub) := by
      rw [hq Q {s} s (by simp only [Q, List.forall_mem_map]; simp)]
      exact ⟨c, (hQ c).2 fun _ h _ => h, rfl⟩
    rw [mem_famD] at hd
    have hs : d.σ α = d.σ β := hd ⟨s, .same α β⟩ (by simp) rfl
    have hd' := (hQ d).1 (mem_famD.2 fun e he h => hd e (by simp [he]) h)
    refine ⟨fun k => d.u k β, (congrArg q (view_eq_of_claims fun κ hκ => ?_)).symm.trans e⟩
    by_cases hm : κ.mentions β
    swap
    · exact hd' κ ((off _ _ κ hm).1 hκ) hm
    -- a claim about `β` is read at `α`, except for the value of a handle-level kind
    have r : ∀ h, ∃ g, g ≠ β ∧ Function.update c.σ β (c.σ α) h = c.σ g ∧ d.σ h = d.σ g := fun h => by
      by_cases hh : h = β
      · exact ⟨α, hαβ, by simp [hh], by rw [hh, hs]⟩
      · exact ⟨h, hh, by simp [hh], rfl⟩
    rcases κ with ⟨h, k, b⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain rfl : h = β := hm
      cases hk : sub k
      · simpa [satD, Case.at, hk] using hκ
      · have := hd' (.attr α k b) (by simpa [satD, Case.at, hk] using hκ) hαβ
        simpa [satD, Case.at, hk, hs] using this
    all_goals
      obtain ⟨g, hg, e1, e2⟩ := r h
      obtain ⟨g', hg', e1', e2'⟩ := r h'
      simp only [satD, e1, e1', e2, e2'] at hκ ⊢
    · exact hd' (.same g g') hκ (by simp [Claim.mentions, hg, hg'])
    · exact hd' (.apart g g') hκ (by simp [Claim.mentions, hg, hg'])
  · intro hq Q acc s hQ
    refine Set.Subset.antisymm (Set.image_mono fun c hc => mem_famD.2 fun e he => mem_famD.1 hc e (by simp [he])) ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨w, hw⟩ := hq c
    refine ⟨_, mem_famD.2 fun e he hes => ?_, hw⟩
    rcases List.mem_append.1 he with he | he
    · exact (off c w _ (hQ e he)).2 (mem_famD.1 hc e he hes)
    · obtain rfl := List.mem_singleton.1 he
      simp [satD, hαβ]

/-- Before the rewriting β is absent.  Afterwards only α is, as no claim is about β any more. -/
theorem replaced_handle_open :
    Field (famD deRe inquiry Set.univ) presentβ = {false} ∧
      Field (famD deRe (mergeQ βtoα inquiry) Set.univ) presentβ = Set.univ ∧
      Field (famD deRe (mergeQ βtoα inquiry) Set.univ) presentα = {false} := by
  have hm : ∀ c, c ∈ famD deRe (mergeQ βtoα inquiry) Set.univ ↔
      c.v .called (c.σ 0) = true ∧ c.v .present (c.σ 0) = false := by
    simp [mem_famD, mergeQ, inquiry, satD, Claim.rename, βtoα]
  refine ⟨(Field.determined_iff).1 ⟨accepted_discrepancy.1.1, fun c hc => ((mem_inquiry_univ c).1 hc).2.1⟩,
    Set.eq_univ_of_forall fun b => ⟨mk 0 1 (fun n => n == 1 && b) (fun _ => true), (hm _).2 (by simp [mk]), ?_⟩, ?_⟩
  · simp [presentβ, mk]
  · rw [← merge_keeps_present _ presentα_merge_invariant]
    exact (Field.determined_iff).1 accepted_discrepancy.1

/-- `content Q s` is what source `s` by itself admits on the record `Q`, for claims of any kind. -/
theorem recoverable_iff {Q R S M : Type*} (content : Q → S → Set M) (D : Q → R) :
    (∃ W : R → Set S → Set M, ∀ x acc, W (D x) acc = ⋂ s ∈ acc, content x s) ↔
      ∀ x y, D x = D y → content x = content y := by
  constructor
  · rintro ⟨W, hW⟩ x y h
    funext s
    simpa [h, hW y] using (hW x {s}).symm
  · intro h
    refine ⟨fun r acc => ⋂ s ∈ acc, Function.extend D content (fun _ _ => ∅) r s, fun x acc => ?_⟩
    dsimp only
    rw [Function.FactorsThrough.extend_apply (fun x y e => h x y e)]

/-- The three things kept are the rewritten record, the claims about identity as they were made, with their sources,
and the accepted family. -/
theorem link_not_enough :
    ¬ ∃ W : List E → List E → Set C → Set C, ∀ Q : List E,
      W (mergeQ βtoα Q) (Q.filter fun e => e.claim matches .same _ _ | .apart _ _) (famD deRe Q Set.univ) =
        famD deRe Q noId := by
  rintro ⟨W, hW⟩
  have h := hW inquiry
  rw [merged_records_agree, accepted_families_agree] at h
  exact withdrawals_differ (h.symm.trans (hW inquiry'))

end Cascade.Reference.Identity
