import CascadeMemory.Reference.Identity.SameCandidate

/-!
# Realizing flags by numbered subjects, and questions read through a merge

A coupled flag assignment is the view of a case, whose subjects are natural numbers, iff its identity classes embed in
`ℕ` (`realizable_iff_class_embedding`).  The family of a merged claim list is the preimage of the original family under
`precomp` (`merged_family_preimage`).  If every admitted case encodes the renaming, a handle-level question has on the
original family the field that its composite with `precomp` has on the merged one (`field_of_translated_merge`).
-/

namespace Cascade.Reference.Identity.TokenBudget
open Identity

variable {H K S : Type} {sub : K → Bool}

def flagSetoid (F : Flags H K) (hc : Coupled sub F) : Setoid H where
  r x y := F.same x y = true
  iseqv := ⟨hc.refl, fun {x y} => hc.symm x y, fun {x y z} => hc.trans x y z⟩

theorem realizable_iff_class_embedding (F : Flags H K) (hc : Coupled sub F) :
    (∃ c : Case H K, view sub c = F) ↔ Nonempty (Quotient (flagSetoid F hc) ↪ Nat) := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    let qcode : Quotient (flagSetoid (view sub c) hc) → Nat :=
      Quotient.lift c.σ (by intro a b hab; exact of_decide_eq_true hab)
    refine ⟨⟨qcode, ?_⟩⟩
    intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        apply Quotient.sound
        exact decide_eq_true h
  · rintro ⟨j⟩
    let code : H → Nat := fun h => j (Quotient.mk (flagSetoid F hc) h)
    have eqc (h h' : H) : code h = code h' ↔ F.same h h' = «true» := by
      constructor
      · intro e
        exact Quotient.exact (j.injective e)
      · intro e
        exact congrArg j (Quotient.sound e)
    let v : K → Nat → Bool := fun k n =>
      if p : ∃ h : H, code h = n then F.val k (Classical.choose p) else false
    let c : Case H K := ⟨code, v, F.val⟩
    refine ⟨c, ?_⟩
    cases F with
    | mk same val =>
      simp only [view, Flags.mk.injEq]
      constructor
      · funext h h'
        change decide (code h = code h') = same h h'
        cases e : same h h' <;> simp_all
      · funext k h
        change (if sub k then v k (code h) else val k h) = val k h
        cases hk : sub k
        · rfl
        · simp only [ite_true]
          have p : ∃ h' : H, code h' = code h := ⟨h,rfl⟩
          simp only [v, dite_eq_left p]
          exact hc.cong k hk _ _ ((eqc _ _).1 (Classical.choose_spec p))

theorem merged_family_preimage (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S) :
    famD sub (mergeQ ρ Q) acc = (precomp ρ) ⁻¹' famD sub Q acc := by
  ext c
  constructor
  · exact precomp_mem_of_merged
  · intro h
    apply mem_famD.2
    intro e he hs
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact (satD_rename ρ c e0.claim).2 (mem_famD.1 h e0 he0 hs)

theorem field_of_translated_merge {A : Type} (ρ : H → H) (Q : List (Entry S H K)) (acc : Set S)
    (hid : ∀ c ∈ famD sub Q acc, Encodes sub ρ c) (q : Flags H K → A) :
    Cascade.Answer.Field (famD sub Q acc) (q ∘ view sub) =
      Cascade.Answer.Field (famD sub (mergeQ ρ Q) acc) ((q ∘ view sub) ∘ precomp ρ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c, hc, rfl⟩
    have h := hid c hc
    have hv : view sub (precomp ρ c) = view sub c := by
      simp only [view, Flags.mk.injEq]
      constructor
      · funext x y
        simp [precomp, (h x).1, (h y).1]
      · funext k x
        cases hk : sub k
        · simpa [Case.at, precomp, hk] using (h x).2 k hk
        · simp [Case.at, precomp, hk, (h x).1]
    refine ⟨c, ?_, congrArg q hv⟩
    rw [merged_family_preimage]
    exact mem_famD.2 (fun e he hs => (satD_precomp h e.claim).2 (mem_famD.1 hc e he hs))
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨precomp ρ c, precomp_mem_of_merged hc, rfl⟩

end Cascade.Reference.Identity.TokenBudget
