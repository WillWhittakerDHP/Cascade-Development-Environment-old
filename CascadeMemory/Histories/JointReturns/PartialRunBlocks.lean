import CascadeMemory.Histories.JointReturns.PartialRuns
import CascadeMemory.Histories.JointReturns.UnavoidableCuts

/-!
# Possible joint returns of deterministic parts that may stop

`exists_jointReturns_iff_blocks` asks that both parts execute their whole words.  Without that, a possible joint return
is a pair of ordered, distinct cuts, each with its two sides in one block, at which both presents are defined and
equal (`exists_jointReturns_iff_blocks_of_partial`).  If only one part moves between the cuts (`b₁ = b₂`), this is a
return of that part within a block, at a position of which the idle part still has a present.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.DeterministicRuns

open OrderedCuts BlockReturns UnavoidableCuts
open Inquiry.Revision.Redesignation (DLTS DLTS.exec JointReturns JointWord present)

variable {L σ τ : Type}

theorem exists_jointReturns_iff_blocks_of_partial (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L)
    {u v : List L} (hu : ∀ l ∈ u, A l = true) (hv : ∀ l ∈ v, B l = true)
    (hj : Inquiry.Revision.Redesignation.proj B u = Inquiry.Revision.Redesignation.proj A v) :
    (∃ w, JointWord A B u v w ∧ JointReturns A B S T w) ↔
      ∃ a₁ a₂ b₁ b₂, a₁ ≤ a₂ ∧ a₂ ≤ u.length ∧ b₁ ≤ b₂ ∧ b₂ ≤ v.length ∧ (a₁ < a₂ ∨ b₁ < b₂) ∧
        block (P A) (P B) u a₁ = block (P A) (P B) v b₁ ∧ block (P A) (P B) u a₂ = block (P A) (P B) v b₂ ∧
        (present S u a₁).isSome ∧ (present T v b₁).isSome ∧
        present S u a₁ = present S u a₂ ∧ present T v b₁ = present T v b₂ := by
  have hj' : proj (fun a => P A a ∧ P B a) u = proj (fun a => P A a ∧ P B a) v := by
    rw [shared_eq_projB A B hu, shared_eq_projA A B hv, hj]
  constructor
  · rintro ⟨w, hw, i, j, hij, hjw, hs, he⟩
    have hw' := (realizes_iff A B u v w).2 hw
    have hc : ∀ k ≤ w.length, ConsistentCut (P A) (P B) u v (cutAt (P A) (P B) w k) := fun k hk =>
      consistent_of_passes _ _ (isCut_cutAt _ _ hw' k) (passes_cutAt _ _ hw' hk)
    have ci := (consistentCut_iff_block _ _ hj' _).1 (hc i (by omega))
    have cj := (consistentCut_iff_block _ _ hj' _).1 (hc j hjw)
    have hne := cut_ne_of_lt (P A) (P B) hw'.1 hij hjw
    have h1 := (proj_take_prefix (P A) w hij.le).length_le
    have h2 := (proj_take_prefix (P B) w hij.le).length_le
    rw [jointPresent_eq A B S T hw] at hs he
    rw [jointPresent_eq A B S T hw] at he
    have some_of : ∀ {p : Option σ × Option τ}, (optPair p).isSome → p.1.isSome ∧ p.2.isSome := by
      rintro ⟨_ | _, _ | _⟩ <;> simp [optPair]
    have si := some_of hs
    have sj := some_of (he ▸ hs)
    have e := Prod.ext_iff.1 (optPair_inj si.1 si.2 sj.1 sj.2 he)
    refine ⟨_, _, _, _, h1, cj.1.1, h2, cj.1.2, ?_, ci.2, cj.2, si.1, si.2, e.1, e.2⟩
    by_contra h
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  · rintro ⟨a₁, a₂, b₁, b₂, ha, ha₂, hb, hb₂, hne, e₁, e₂, sa, sb, ea, eb⟩
    exact jointReturns_of_cuts A B S T hu hv hj' (c₁ := (a₁, b₁)) (c₂ := (a₂, b₂))
      ((consistentCut_iff_block _ _ hj' _).2 ⟨⟨ha.trans ha₂, hb.trans hb₂⟩, e₁⟩)
      ((consistentCut_iff_block _ _ hj' _).2 ⟨⟨ha₂, hb₂⟩, e₂⟩) ⟨ha, hb⟩
      (fun h => by simp only [Prod.mk.injEq] at h; omega) sa sb ea eb

end Cascade.Histories.JointReturns.DeterministicRuns
