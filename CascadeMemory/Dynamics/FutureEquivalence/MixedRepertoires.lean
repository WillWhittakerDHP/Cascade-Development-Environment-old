import CascadeMemory.Dynamics.FutureEquivalence.Exchange

/-!
# Exchange when report types are added

`Y`-reports exchange up to later `Y`-reports, and new `Z`-reports commute with them.  If the `Z`-reports also exchange
among themselves, then all reports exchange up to all later reports (`exchangeOn_union`), and
`block_perm_futEq_of_closedOn` applies to blocks that mix the two kinds.  The present answer need not respect the
`Z`-reports, as it must in `Observation.Retention.fut_union_of_commute`.

For permuting a block of `Y`-reports, it is enough that `R` is closed under `Y`-reports and holds the state in which
the block begins (`block_perm_futEq_of_closedOn`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.Exchange

open Withdrawal.Ledgers.EntryLedger (Fut runOps runOps_cons runOps_append fut_univ_runOps)
open Inquiry.Revision (fut_equivalence)

variable {S X α : Type*} {δ : S → X → S} {D : S → α} {R : Set S} {Y Z : Set X}

theorem exchangeOn_union (hR : ClosedUnder δ R) (hYZ : Y ∪ Z = Set.univ)
    (hY : ∀ s ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, Fut δ D Y (δ (δ s x) y) (δ (δ s y) x))
    (hc : ∀ s ∈ R, ∀ x ∈ Y, ∀ z ∈ Z, δ (δ s x) z = δ (δ s z) x) (hZ : ExchangeOn δ D R Z) :
    ExchangeOn δ D R Set.univ := by
  have mem (x : X) : x ∈ Y ∨ x ∈ Z := hYZ.symm.subset trivial
  have key {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (w : List X) : ∀ v : List X, (∀ a ∈ v, a ∈ Y) → ∀ s ∈ R,
      D (runOps δ (runOps δ (δ (δ s x) y) v) w) = D (runOps δ (runOps δ (δ (δ s y) x) v) w) := by
    have comm {z : X} (hz : z ∈ Z) (v : List X) : (∀ a ∈ v, a ∈ Y) → ∀ s ∈ R,
        δ (runOps δ s v) z = runOps δ (δ s z) v := by
      induction v with
      | nil => exact fun _ _ _ => rfl
      | cons a v ih =>
        intro hv s hs
        rw [runOps_cons, runOps_cons, ih (fun b hb => hv b (.tail _ hb)) _ (hR s hs a), hc s hs a (hv a (.head _)) z hz]
    induction w with
    | nil => exact fun v hv s hs => hY s hs x hx y hy v hv
    | cons z w ih =>
      intro v hv s hs
      rcases mem z with hz | hz
      · have := ih (v ++ [z]) (by simpa [or_imp, forall_and] using ⟨hv, hz⟩) s hs
        rwa [runOps_append, runOps_append] at this
      · have h {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) :
            δ (runOps δ (δ (δ s a) b) v) z = runOps δ (δ (δ (δ s z) a) b) v := by
          rw [comm hz v hv _ (hR _ (hR s hs a) b), hc _ (hR s hs a) b hb z hz, hc s hs a ha z hz]
        rw [runOps_cons, runOps_cons, h hx hy, h hy hx]
        exact ih v hv _ (hR s hs z)
  intro s hs x _ y _
  rcases mem x with hx | hx <;> rcases mem y with hy | hy
  · exact fun w _ => key hx hy w [] (by simp) s hs
  · exact hc s hs x hx y hy ▸ (fut_equivalence _).refl _
  · exact hc s hs y hy x hx ▸ (fut_equivalence _).refl _
  · exact hZ s hs x hx y hy

theorem block_perm_futEq_of_closedOn (hR : ∀ s ∈ R, ∀ x ∈ Y, δ s x ∈ R) (hex : ExchangeOn δ D R Y) {s : S}
    {pre : List X} (hs : runOps δ s pre ∈ R) (suf : List X) {b b' : List X} (hp : b.Perm b') (hY : ∀ x ∈ b, x ∈ Y) :
    Fut δ D Set.univ (runOps δ s (pre ++ b ++ suf)) (runOps δ s (pre ++ b' ++ suf)) := by
  simp only [runOps_append]
  refine fut_univ_runOps ?_ suf
  generalize runOps δ s pre = t at hs
  induction hp generalizing t with
  | nil => exact (fut_equivalence _).refl _
  | cons x _ ih => exact ih (fun a ha => hY a (.tail _ ha)) _ (hR t hs x (hY x (.head _)))
  | swap x y l => exact fut_univ_runOps (hex t hs y (hY y (by simp)) x (hY x (by simp))) l
  | trans h₁ _ ih₁ ih₂ => exact (fut_equivalence _).trans (ih₁ hY t hs) (ih₂ (fun a ha => hY a (h₁.mem_iff.2 ha)) t hs)

end Cascade.Dynamics.FutureEquivalence.Exchange
