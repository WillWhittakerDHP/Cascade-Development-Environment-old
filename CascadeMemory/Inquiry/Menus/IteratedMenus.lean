import Mathlib.Data.Set.Prod

/-!
# Menus over successive commitments

For a part whose condition is changed by use, the menus it offers now do not decide those it can offer
later.  In each round a procedure is committed, a question is then named, and what is demanded next may depend
on the question and on what the investigator then knows of the condition reached.  One part serves in place of
another against every such demand iff a relation that is checked one commitment at a time, an alternating
simulation, holds between them.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Iterated

universe u
variable {X Y Z : Type u} {K Q : Type*}

/-- `C x k S N`: at `x` some procedure sets the shared control to `k`, guarantees the questions `S`,
and, once the question `q` is named, leaves the part at some `x'` with `(q, x') ∈ N`, not of the investigator's
choosing.  So a reading may change the part in a way that depends on what is read.  `N` covers every question
that may be named, those outside `S` included, as when the question is put to a surrounding part.  A traversal
or an imposed context is a value of the control, and so is a revision of the account, if the conditions record
the account.

Here `x` is what the investigator knows of the part, since the procedure is chosen in the light of it.  If the
condition is hidden, `x` is the set of conditions that the record leaves possible, `S` holds the questions
that, after the procedure, one way of answering from what is read gets right at every one of them, and `x'` is
the set left after what is read. -/
abbrev Commitments (X : Type u) (K Q : Type*) := X → K → Set Q → Set (Q × X) → Prop

/-- Every commitment at `x` is matched at `y` by one, perhaps another procedure, with the same control value
and at least the same questions, whose every result is related to a result of the first under the same named
question.  The relation warrants putting `y` in place of `x` and not conversely.  The matching procedure may
depend on `x` and `y`, so these must be what the investigator knows: for hidden conditions, a simulation between
the sets of possible conditions warrants the replacement, and one between the conditions themselves need not. -/
def IsSim (C : Commitments X K Q) (D : Commitments Y K Q) (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y → ∀ k S N, C x k S N → ∃ T N', D y k T N' ∧ S ⊆ T ∧ ∀ w ∈ N', ∃ x', (w.1, x') ∈ N ∧ R x' w.2

/-- What a surrounding may demand: a commitment at control value `k` that offers the menu `M` and, whichever
question `q` the surrounding names, leaves the part able to meet `t q`; any one of several demands, which the
surrounding names; or one of several, which the investigator names from what is then known of the part.  `all`
of an empty family is always met, and as `t q` it asks nothing after `q`. -/
inductive Demand (K Q : Type*)
  | ask (k : K) (M : Set Q) (t : Q → Demand K Q)
  | all {I : Type u} (t : I → Demand K Q)
  | any {I : Type u} (t : I → Demand K Q)

/-- The part can meet the demand from `x`, by choices that may depend on what is known at each round. -/
def Meets (C : Commitments X K Q) : Demand.{u} K Q → X → Prop
  | .ask k M t, x => ∃ S N, C x k S N ∧ M ⊆ S ∧ ∀ w ∈ N, Meets C (t w.1) w.2
  | .all t, x => ∀ i, Meets C (t i) x
  | .any t, x => ∃ i, Meets C (t i) x

variable {C : Commitments X K Q} {D : Commitments Y K Q}

theorem IsSim.meets {R : X → Y → Prop} (hR : IsSim C D R) (t : Demand.{u} K Q) :
    ∀ {x y}, R x y → Meets C t x → Meets D t y := by
  induction t with
  | ask k M t ih =>
    rintro x y h ⟨S, N, hC, hM, ht⟩
    obtain ⟨T, N', hD, hS, hN⟩ := hR x y h k S N hC
    refine ⟨T, N', hD, hM.trans hS, fun w hw => ?_⟩
    obtain ⟨x', hx', h'⟩ := hN w hw
    exact ih w.1 h' (ht _ hx')
  | all t ih => exact fun h ht i => ih i h (ht i)
  | any t ih => exact fun h ⟨i, ht⟩ => ⟨i, ih i h ht⟩

theorem exists_isSim_iff {x : X} {y : Y} :
    (∃ R, IsSim C D R ∧ R x y) ↔ ∀ t : Demand.{u} K Q, Meets C t x → Meets D t y := by
  refine ⟨fun ⟨R, hR, h⟩ t => hR.meets t h, fun h => ⟨fun x y => ∀ t, Meets C t x → Meets D t y, ?_, h⟩⟩
  intro x y h k S N hC
  by_contra! hn
  let B (q : Q) := {y' | ∀ x', (q, x') ∈ N → ∃ t : Demand.{u} K Q, Meets C t x' ∧ ¬ Meets D t y'}
  choose t ht hf using fun q (b : B q) (x' : {x' | (q, x') ∈ N}) => b.2 x' x'.2
  obtain ⟨T, N', hD, hS, hN⟩ := h (.ask k S fun q => .all fun b => .any (t q b))
    ⟨S, N, hC, subset_rfl, fun w hw b => ⟨⟨w.2, hw⟩, ht w.1 b _⟩⟩
  obtain ⟨w, hw, hb⟩ := hn T N' hD hS
  obtain ⟨x', hx'⟩ := hN w hw ⟨w.2, by simpa [B] using hb⟩
  exact hf _ _ x' hx'

/-- The part beside a surrounding that is itself changed by use, driven by the same control and with one
reading in total: the questions are united, the same question is named for both, and the two conditions reached
do not otherwise constrain each other. -/
def beside (C : Commitments X K Q) (E : Commitments Z K Q) : Commitments (X × Z) K Q :=
  fun w k U W => ∃ S N F L, C w.1 k S N ∧ E w.2 k F L ∧ U = S ∪ F ∧
    W = {w | (w.1, w.2.1) ∈ N ∧ (w.1, w.2.2) ∈ L}

theorem IsSim.beside {R : X → Y → Prop} (hR : IsSim C D R) (E : Commitments Z K Q) :
    IsSim (beside C E) (beside D E) fun w v => R w.1 v.1 ∧ w.2 = v.2 := by
  rintro ⟨x, z⟩ ⟨y, _⟩ ⟨h, rfl⟩ k _ _ ⟨S, N, F, L, hC, hE, rfl, rfl⟩
  obtain ⟨T, N', hD, hS, hN⟩ := hR x y h k S N hC
  refine ⟨_, _, ⟨T, N', F, L, hD, hE, rfl, rfl⟩, Set.union_subset_union_left F hS, ?_⟩
  rintro ⟨q, y', z'⟩ ⟨hy', hz'⟩
  obtain ⟨x', hx', h'⟩ := hN (q, y') hy'
  exact ⟨(x', z'), ⟨hx', hz'⟩, h', rfl⟩

end Cascade.Inquiry.Menus.Iterated
