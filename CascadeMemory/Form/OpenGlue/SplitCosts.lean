import Form.OpenGlue.Local
import Form.Witness
import Mathlib.Tactic.Linarith

/-!
# Licences evaluated by the split procedure

`Split.askLocal` answers a route question from two pieces of the top completion, two of the bottom, and the checks
`knownOK` and `resolved`.  Everything in it that evaluates a licence can be done once, before any question is asked:
`prepare` does so and counts, `prepare_ask` answers every question about the presentation from the result, and
`prepare_snd_le` bounds the count.  Any number of questions about one presentation therefore cost one preparation.

Two limits.  The inside piece costs one licence for every ordered pair of inner holders with a sealed-inside end, kept
or not (`topInOf_snd`), so a bound by the edges it keeps is false (`Unlicensed.counts`).  And reusing the outside piece of
one presentation for another, when the premise `Split.outsideAgreeB` holds and its licences are checked again, evaluates
at least as many licences as building the piece afresh (`rebuild_le_recheck`): what such reuse can save is the search that
summarizes the piece.  Steps of the searches are not counted here.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.SplitCosts
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open _root_.Form.Pres.Open.Split Cascade.TreeFamily

variable (σ : Split) (R : Pres)

/-! ## The inside piece -/

private theorem sum_pairs {α : Type} (q : α → Prop) [DecidablePred q] (L M : List α) :
    ((L.flatMap fun a => M.map fun c => (a, c)).map fun e => if q e.1 ∨ q e.2 then 1 else 0).sum +
      (L.filter (¬ q ·)).length * (M.filter (¬ q ·)).length = L.length * M.length := by
  have row (a : α) : ((M.map fun c => (a, c)).map fun e => if q e.1 ∨ q e.2 then 1 else 0).sum +
      (if q a then 0 else (M.filter (¬ q ·)).length) = M.length := by
    induction M with
    | nil => simp
    | cons c M ih =>
      by_cases ha : q a <;> by_cases hc : q c <;> simp [ha, hc] at ih ⊢ <;> omega
  induction L with
  | nil => simp
  | cons a L ih =>
    have := row a
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
    by_cases ha : q a <;> simp [ha] at this ih ⊢ <;> nlinarith

theorem filterCount_snd {α : Type} (f : α → Bool × ℕ) (l : List α) :
    (filterCount f l).2 = (l.map fun x => (f x).2).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [filterCount, ih]

theorem topInOf_snd (t : List (ℕ × Side)) :
    (topInOf R t).2 + (faceOf t).length * (faceOf t).length = (innerOf t).length * (innerOf t).length := by
  have hf : (faceOf t).length = ((innerOf t).filter (¬ ·.2 = .ins)).length := by
    simp only [faceOf, innerOf, List.length_map, List.filter_filter]
    congr 2; funext a; cases a.2 <;> rfl
  rw [hf, ← sum_pairs (fun a : ℕ × Side => a.2 = .ins) (innerOf t) (innerOf t)]
  simp only [topInOf, filterCount_snd, apply_ite Prod.snd]

/-! ## The whole procedure -/

/-- `knownOK`, with the licences it evaluates: for each known connection, a search through the pairs of holders below its
ends that stops at the first licensed pair. -/
def knownC : Bool × ℕ :=
  let r := mapCount (fun e => anyCount (fun q : ℕ × ℕ => R.lic (some q.1) (some q.2))
    (R.holdersBelow e.1 ×ˢ R.holdersBelow e.2)) R.known
  (r.1.all id, r.2)

/-- `resolved`, with the licences it evaluates: at most one for each known connection. -/
def resolvedC : Bool × ℕ :=
  let r := mapCount (fun e => if (R.isHolder e.1 && R.isHolder e.2 && !decide (e.1 ∈ R.unsettled) &&
    !decide (e.2 ∈ R.unsettled)) then (R.lic (some e.1) (some e.2), 1) else (false, 0)) R.known
  (r.1.all id && R.refs.all fun x => decide (x ∈ R.unsettled) || R.settledBelow x, r.2)

/-- What the split procedure needs from licences: the sealing table, the two pieces of the top, and the outcomes of the
two checks. -/
structure Prepared where
  table : List (ℕ × Side)
  inTop : List Edge
  outTop : List Edge
  known : Bool
  resolved : Bool

/-- The preparation, with the licences it evaluates. -/
def prepare : Prepared × ℕ :=
  let t := σ.sealTC R
  let i := topInOf R t.1
  let k := knownC R
  let r := resolvedC R
  (⟨t.1, i.1, topOutOf R t.1, k.1, r.1⟩,
    t.2 + i.2 + (outerOf R t.1).length * (outerOf R t.1).length + k.2 + r.2)

namespace Prepared
variable (A : Prepared)

/-- The sealed side of a leaf of the bottom, read off the table. -/
def side (a : ℕ) : Side := ((R.bot.owner a).bind (A.table.lookup ·)).getD .out

/-- The split procedure from a preparation.  It evaluates no licence. -/
def ask (S T : List ℕ) (ℓ : ℕ) : Out :=
  let inside := fun e : Edge => decide (A.side R e.1 = .ins) || decide (A.side R e.2 = .ins)
  if !R.wellDeclared then .unsupported msgMalformed
  else if !(S ++ T).all (fun x => decide (x ∈ R.refs)) then .unsupported msgUndeclared
  else if !settledB R S T then .unsupported msgUnsettled
  else if !(σ.innerB R S && σ.innerB R T) then .unsupported msgOuter
  else if !(R.presOK && A.known) then .noAdmissible
  else if !sRouteB (unitE A.inTop ++ summ A.outTop (faceOf A.table) ℓ) (R.topSet S) (R.topSet T) ℓ then
    .determined false
  else if !A.resolved then .unsupported msgUnresolved
  else if sRouteB (unitE (R.bot.E.filter inside) ++ summ (R.bot.E.filter (!inside ·))
      (R.bot.leaves.filter fun a => decide (A.side R a = .face)).dedup ℓ) (R.botSet S) (R.botSet T) ℓ then
    .determined true
  else .underdetermined

end Prepared

theorem knownC_fst : (knownC R).1 = R.knownOK := by
  rw [Bool.eq_iff_iff]
  simp only [knownC, mapCount_fst, anyCount_fst, knownOK, holdersBelow, List.all_map, List.all_eq_true,
    Function.comp_apply, id, List.any_eq_true, List.mem_product, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists]
  exact forall₂_congr fun e _ => ⟨fun ⟨a, b, h, l⟩ => ⟨a, h.1.1, b, h.2.1, ⟨h.1.2, h.2.2⟩, l⟩,
    fun ⟨a, h, b, h', c, l⟩ => ⟨a, b, ⟨⟨h, c.1⟩, h', c.2⟩, l⟩⟩

theorem resolvedC_fst : (resolvedC R).1 = R.resolved := by
  simp only [resolvedC, mapCount_fst, List.all_map, Pres.resolved, settledBelow]
  congr 2; funext e
  simp only [Function.comp_apply, id]
  split <;> simp_all

theorem side_eq (hr : R.resolved = true) {a : ℕ} (ha : a ∈ R.bot.leaves) :
    (prepare σ R).1.side R a = σ.lside R R.bot a := by
  have look : ∀ (l : List ℕ) (o : ℕ), o ∈ l → (l.map fun h => (h, σ.sside R h)).lookup o = some (σ.sside R o) := by
    intro l o ho
    induction l with
    | nil => simp at ho
    | cons b l ih =>
      by_cases h : o = b
      · simp [h]
      · simpa [List.lookup, h, beq_eq_false_iff_ne.2 h] using ih (List.mem_of_ne_of_mem h ho)
  have ht : (prepare σ R).1.table = _ := σ.sealT_eq R
  cases ho : R.bot.owner a with
  | none => simp [Prepared.side, lside, ho]
  | some o =>
    have := R.mem_holders.2 ((R.bot_completes hr).own a ha o ho).1
    simp [Prepared.side, lside, ho, ht, look _ o (List.mem_dedup.2 this)]

theorem prepare_ask (S T : List ℕ) (ℓ : ℕ) : (prepare σ R).1.ask σ R S T ℓ = σ.askLocal R S T ℓ := by
  have hk : (prepare σ R).1.known = R.knownOK := knownC_fst R
  have hr : (prepare σ R).1.resolved = R.resolved := resolvedC_fst R
  have hy : sRouteB (unitE (prepare σ R).1.inTop ++ summ (prepare σ R).1.outTop (faceOf (prepare σ R).1.table) ℓ)
    (R.topSet S) (R.topSet T) ℓ = σ.yesWith R (σ.topSumm R ℓ) S T ℓ := rfl
  have hb : R.resolved = true → sRouteB (unitE (R.bot.E.filter fun e => decide ((prepare σ R).1.side R e.1 = .ins) ||
      decide ((prepare σ R).1.side R e.2 = .ins)) ++ summ (R.bot.E.filter fun e =>
        !(decide ((prepare σ R).1.side R e.1 = .ins) || decide ((prepare σ R).1.side R e.2 = .ins)))
      (R.bot.leaves.filter fun a => decide ((prepare σ R).1.side R a = .face)).dedup ℓ) (R.botSet S) (R.botSet T) ℓ =
      σ.botWith R (σ.botSumm R ℓ) S T ℓ := fun h => by
    have hl := (R.bot_completes h).edges
    have hi : ∀ e ∈ R.bot.E, (decide ((prepare σ R).1.side R e.1 = .ins) ||
        decide ((prepare σ R).1.side R e.2 = .ins)) = σ.touches R R.bot e := fun e he => by
      rw [side_eq σ R h (hl e he).1, side_eq σ R h (hl e he).2]; rfl
    rw [List.filter_congr hi, List.filter_congr fun e he => congrArg _ (hi e he),
      List.filter_congr (q := fun a => decide (σ.lside R R.bot a = .face)) fun a ha => by rw [side_eq σ R h ha]]
    rfl
  simp only [Prepared.ask, askLocal, askWith, hk, hr, hy]
  by_cases h : R.resolved = true
  · simp only [hb h]
  · simp [h]

theorem prepare_snd_le : (prepare σ R).2 ≤ (σ.insH R).length * (2 + 2 * (σ.outH R).length) +
    (σ.innerH R).length ^ 2 + (σ.outerL R).length ^ 2 +
    (R.known.map fun e => (R.holdersBelow e.1).length * (R.holdersBelow e.2).length).sum + R.known.length := by
  have hs := σ.sealTC_snd_le R
  have hi : (topInOf R (σ.sealTC R).1).2 ≤ (σ.innerH R).length ^ 2 := by
    have := topInOf_snd R (σ.sealTC R).1
    rw [show (innerOf (σ.sealTC R).1).length = _ from σ.innerOf_length R] at this
    nlinarith
  have hk : (knownC R).2 ≤ (R.known.map fun e => (R.holdersBelow e.1).length * (R.holdersBelow e.2).length).sum := by
    simp only [knownC]
    induction R.known with
    | nil => simp [mapCount]
    | cons e l ih =>
      have := anyCount_snd_le (fun q : ℕ × ℕ => R.lic (some q.1) (some q.2)) (R.holdersBelow e.1 ×ˢ R.holdersBelow e.2)
      rw [List.length_product] at this
      simpa [mapCount] using Nat.add_le_add this ih
  have hr : (resolvedC R).2 ≤ R.known.length := by
    refine (mapCount_snd_le _ (fun _ => true) 1 _ (fun e _ _ => ?_) (by simp)).trans (by simp)
    split <;> simp
  have ho : (outerOf R (σ.sealTC R).1).length * (outerOf R (σ.sealTC R).1).length = (σ.outerL R).length ^ 2 :=
    (sq _).symm
  simp only [prepare]
  omega

/-! ## Reuse for another presentation -/

/-- The licences of `outsideAgreeB`, counted: a search for a pair of outer owners of `R` on which `R'` licenses otherwise
than `R`, whose own licences are taken as stored. -/
def recheck (R' : Pres) : Bool × ℕ :=
  anyCount (fun q : Option ℕ × Option ℕ => R'.lic q.1 q.2 != R.lic q.1 q.2) (σ.outerOwners R ×ˢ σ.outerOwners R)

theorem rebuild_le_recheck {R' : Pres} (h : σ.outsideAgreeB R R' = true) :
    (σ.topOutC R').2 ≤ (σ.sealTC R').2 + (recheck σ R R').2 := by
  simp only [outsideAgreeB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have all : ∀ (f : Option ℕ × Option ℕ → Bool) l, (∀ x ∈ l, f x = false) → (anyCount f l).2 = l.length := by
    intro f l hl
    induction l with
    | nil => rfl
    | cons x l ih => simp [anyCount, hl x (by simp), ih fun y hy => hl y (by simp [hy])]
  have hr : (recheck σ R R').2 = (σ.outerOwners R).length * (σ.outerOwners R).length := by
    rw [recheck, all _ _ fun q hq => ?_, List.length_product]
    simpa using h.2 q.1 (List.mem_product.1 hq).1 q.2 (List.mem_product.1 hq).2
  have hl : (σ.outerL R').length ≤ (σ.outerOwners R).length := by
    have e : σ.outerL R' = R'.holders.dedup.filter (fun x => decide (σ.sside R' x ≠ .ins)) ++ [R'.hub] := by
      simp only [outerL, outerOf, σ.sealT_eq R', List.filter_map, List.map_map]
      exact congrArg (· ++ _) (List.map_id _)
    simp only [e, outerOwners, List.length_append, List.length_cons, List.length_map, List.length_nil]
    refine Nat.add_le_add_right (((List.nodup_dedup _).filter _).subperm fun x hx => ?_).length_le _
    simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq] at hx ⊢
    obtain ⟨a, b⟩ := (h.1.1 x hx.1).resolve_left hx.2
    exact ⟨a, b ▸ hx.2⟩
  have hp : (σ.topOutC R').2 = (σ.sealTC R').2 + (σ.outerL R').length * (σ.outerL R').length := by
    show _ + (List.length _) = _
    simp [List.length_flatMap, outerL, sealT]
  rw [hp, hr]
  exact Nat.add_le_add_left (Nat.mul_le_mul hl hl) _

/-! ## Licences evaluated and none kept -/

namespace Unlicensed

/-- Two closed points under a whole that excludes every connection inside it. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [2, 3], [], [], [], [(1, 1)]⟩

theorem counts : (topIn ⟨[2, 3], []⟩ P).length = 0 ∧ (sealTC ⟨[2, 3], []⟩ P).2 = 4 ∧
    (topInC ⟨[2, 3], []⟩ P).2 = 4 + 2 ^ 2 := by decide

end Unlicensed

end Cascade.Form.OpenGlue.SplitCosts
