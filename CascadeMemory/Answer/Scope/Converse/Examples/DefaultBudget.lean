import CascadeMemory.Answer.Scope.Converse.StateBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases

/-!
# An answered supplied question left unanalysed at the default policy

Eighteen descriptions each denote bearer 0 or nothing, the one premise is a hypothetical contradiction, and
the question is whether some description denotes nothing.  With the premise the search holds no state and the
reply is that no interpretation is admissible.  Without it every ordering of the variables needs more than
100000 states before the last variable of the question, so the comparison run and the single removal are
refused at the default policy.  The hypothesis of `supplied_label_iff` that the report is not `notAnalysed`
is therefore needed.  `Examples.SuppliedStateBudget` computes a small case with an admissible situation.
-/

set_option autoImplicit false

namespace Cascade.Frontier.Problem
variable {pb : Problem}

/-- A finished run held, at each nonempty prefix of the ordering, at most the budget of states. -/
theorem run_done_states {pos lastPos : GV → ℕ} (hp : pb.PosOK pos lastPos) {b : ℕ} {F S ops mx}
    (h : pb.run pos lastPos (some b) = .done F S ops mx) {P rest : List GV} (hs : pb.vars = P ++ rest)
    (hP : P ≠ []) : ∃ F S, pb.Inv P F S ∧ S.length ≤ b := by
  suffices H : ∀ (rest Q F : List GV) pend S ops mx, pb.vars = Q ++ rest → pb.Inv Q F S →
      pb.PendOK pos Q.length pend → (Q ≠ [] → S.length ≤ b) →
      ∀ F' S' ops' mx', pb.loop lastPos (some b) Q.length pend rest F S ops mx = .done F' S' ops' mx' →
      ∀ P r, P ≠ [] → pb.vars = P ++ r → Q.length ≤ P.length → ∃ F S, pb.Inv P F S ∧ S.length ≤ b from
    H pb.vars [] [] _ _ 0 1 (by simp) inv_base (pb.pendOK_init pos) (by simp) F S ops mx h P rest hP hs
      (Nat.zero_le _)
  intro rest
  induction rest with
  | nil =>
    intro Q F pend S ops mx hv hI _ hb F' S' ops' mx' _ P r hP hs hl
    have : P = Q := by
      have := congrArg List.length (hs.symm.trans hv)
      exact (List.append_inj (hs.symm.trans hv) (by simp at this; omega)).1
    exact this ▸ ⟨F, S, hI, hb (this ▸ hP)⟩
  | cons v rest ih =>
    intro Q F pend S ops mx hv hI hpend hb F' S' ops' mx' h P r hP hs hl
    rcases hl.eq_or_lt with e | hlt
    · have : P = Q := (List.append_inj (hs.symm.trans hv) e.symm).1
      exact this ▸ ⟨F, S, hI, hb (this ▸ hP)⟩
    · have hlen : (Q ++ [v]).length = Q.length + 1 := by simp
      simp only [loop] at h
      split at h
      · cases h
      · rename_i hn
        rw [← hlen] at h
        exact ih (Q ++ [v]) _ _ _ _ _ (by simp [hv])
          (inv_step hp hv hI _ _ (hpend.dueG_spec hp hv)) (hlen ▸ hpend.later)
          (fun _ => not_lt.1 hn) _ _ _ _ h P r hP hs (by omega)

/-- A contradictory closed constraint leaves no state, whatever the budget. -/
theorem run_of_closed_false {pos lastPos : GV → ℕ} {b : ℕ} (h : pb.closedOK = false) :
    ∃ F ops mx, pb.run pos lastPos (some b) = .done F [] ops mx := by
  have H : ∀ (rest F : List GV) i pend ops mx, ∃ F' ops' mx',
      pb.loop lastPos (some b) i pend rest F [] ops mx = .done F' [] ops' mx' := by
    intro rest
    induction rest with
    | nil => intros; exact ⟨_, _, _, rfl⟩
    | cons v rest ih => intros; simpa [loop, step, uniq, dedupAdj] using ih ..
  simpa [run, h] using H ..

end Cascade.Frontier.Problem

namespace Cascade.Answer.Scope.Converse.Examples.DefaultBudget
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer Cascade.Frontier

/-- Every search is a run of the frontier program over a legitimate ordering of the variables. -/
theorem runPolar_run (I : InputA) (D : Decider) (q : Question) (b : ℕ) : ∃ vs pos lastPos st,
    (problemWith2 I D q vs).PosOK pos lastPos ∧ (runPolar I D q (some b)).1 =
      (Reference.finishRun (some b) ((problemWith2 I D q vs).run pos lastPos (some b)) st).1 := by
  simp only [runPolar]
  split
  · rename_i h
    exact ⟨_, _, _, _, posOK_of_fastOK h (allVars2_cover I D q), rfl⟩
  · exact ⟨_, _, _, _, posOK_slow _ (List.nodup_dedup _) _ _ _
      (fun c hc u hu => List.mem_dedup.2 (allVars2_cover I D q c hc u hu)), rfl⟩

theorem runFamily_fixed {I : InputA} {T : AtomTable} {q : Question}
    (hv : validateSupplied ⟨I, .fixed T, q⟩ = none) (b k : ℕ) :
    runFamily I (.fixed T) (.polar q) (some b) k = some (runPolar I T.decider q (some b)).1 := by
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff _).1 hv
  have h2' : checkWF I T.decider.wholes = true := h2
  have h3' : checkQ I T.decider.wholes q = true := h3
  simp only [runFamily, (problems_isEmpty_iff _).2 h1, h2, h3, runAdmitted, run, runStats, h2', h3', ite_true]

/-- Eighteen descriptions of bearer 0 or nothing, with the constraints `cs`. -/
def I (cs : List Fml) : InputA := ⟨18, List.replicate 18 [none, some 0], [], [], cs, []⟩

/-- Does some description denote nothing? -/
def q : Question := ⟨.tt, .not (.allQ .tt (.denotes (.v 0)))⟩

def ask (cs : List Fml) : SuppliedAsk := ⟨I cs, .fixed ⟨0, []⟩, q⟩

/-- The search problem of `ask cs` over the ordering `vs`. -/
abbrev problem (cs : List Fml) (vs : List GV) : Problem :=
  problemWith2 (I cs) (AtomTable.decider ⟨0, []⟩) q vs

def tags : List Status := [.hypothetical]

theorem reply : Setting.supplied.askWith Setting.supplied.default (ask [.ff]) =
    .answered .noAdmissible .evaluator := by
  have hv : validateSupplied (ask [.ff]) = none := by decide
  obtain ⟨vs, pos, lastPos, st, -, h⟩ := runPolar_run (I [.ff]) (AtomTable.decider ⟨0, []⟩) q 100000
  have hc : (problem [.ff] vs).closedOK = false := by
    refine Bool.eq_false_iff.2 fun hc => ?_
    simp only [Problem.closedOK, List.all_eq_true, List.mem_filter] at hc
    exact absurd (hc .ff ⟨by simp [problemWith2, constraintsG2, chainParts, bodyParts, q, constraintsG, I,
        compile], rfl⟩) (by decide)
  obtain ⟨F, ops, mx, hr⟩ := Problem.run_of_closed_false (pos := pos) (lastPos := lastPos) (b := 100000) hc
  change dispatch validateSupplied [suppliedRoute (some 100000) 16] (ask [.ff]) = _
  simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, suppliedExec]
  rw [show runFamily (ask [.ff]).input (ask [.ff]).family (.polar (ask [.ff]).q) (some 100000) 16 = _ from
    runFamily_fixed hv 100000 16, h, hr]
  rfl

/-- An ordering containing the members of `A` has a prefix that lacks exactly one of them. -/
theorem exists_last {α : Type} {A : List α} (hA : A ≠ []) : ∀ {l : List α}, A ⊆ l →
    ∃ P v rest, l = P ++ v :: rest ∧ v ∈ A ∧ ∀ u ∈ A, u ∈ P ∨ u = v := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun h => absurd (List.subset_nil.1 h) hA
  | append_singleton l x ih =>
    intro h
    by_cases hx : A ⊆ l
    · obtain ⟨P, v, r, rfl, hv⟩ := ih hx
      exact ⟨P, v, r ++ [x], by simp, hv⟩
    · obtain ⟨u, hu, hul⟩ := (by simpa [List.subset_def] using hx : ∃ u ∈ A, u ∉ l)
      have hux : u = x := by simpa [hul] using h hu
      exact ⟨l, x, [], rfl, hux ▸ hu, fun u hu => by simpa using h hu⟩

/-- The situation in which exactly the descriptions in `s` denote bearer 0. -/
def w (s : Finset ℕ) : GV → ℕ
  | .ref d => if d ∈ s then 1 else 0
  | .ex _ => 1
  | _ => 0

/-- Under any ordering, just before the last reference variable each of the others is still held, free. -/
theorem wide {vs pos lastPos F S ops mx} (hp : (problem [] vs).PosOK pos lastPos) :
    (problem [] vs).run pos lastPos (some 100000) ≠ .done F S ops mx := by
  intro h
  have hcs : ∃ c, (∀ d < 18, GV.ref d ∈ c.vars) ∧
      (problem [] vs).cs = c :: existList (I []) := by
    refine ⟨_, ?_, by simp [problemWith2, constraintsG2, chainParts, bodyParts, q, constraintsG, I]; rfl⟩
    simp only [compile]; decide
  obtain ⟨c, hc, hcs⟩ := hcs
  have hcm : c ∈ (problem [] vs).cs := hcs ▸ List.mem_cons_self
  obtain ⟨P, v, rest, hs, hv, hP⟩ := exists_last (A := (List.range 18).map GV.ref) (by decide)
    (fun u hu => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
      exact hp.cover c hcm _ (hc d (List.mem_range.1 hd)))
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  have hvP : GV.ref j ∉ P := fun hm => by
    have := hp.nodup; rw [hs] at this
    exact (List.nodup_append.1 this).2.2 _ hm _ List.mem_cons_self rfl
  have hin : ∀ d < 18, d ≠ j → GV.ref d ∈ P := fun d hd hne =>
    (hP _ (List.mem_map_of_mem (List.mem_range.2 hd))).resolve_right (by simpa using hne)
  have hne : P ≠ [] := by
    rintro rfl
    rcases eq_or_ne j 0 with rfl | h0
    · simpa using hin 1 (by decide) (by decide)
    · simpa using hin 0 (by decide) h0.symm
  obtain ⟨F, S, ⟨-, hF, hS⟩, hle⟩ := Problem.run_done_states hp h hs hne
  have hgood : ∀ s ∈ ((Finset.range 18).erase j).powerset, F.map (w s) ∈ S.toFinset := by
    intro s hsub
    have hsub := Finset.mem_powerset.1 hsub
    refine List.mem_toFinset.2 ((hS _).2 ⟨w s, ⟨fun u _ => ?_, fun c' hc' hall => ?_⟩, rfl⟩)
    · cases u with
      | ref d =>
        by_cases hd : d < 18
        · have : (I []).refDom d = [0, 1] := by interval_cases d <;> rfl
          change _ ∈ (I []).refDom d
          rw [this]; simp only [w]; split <;> simp
        · have : d ∉ s := fun hm => hd (Finset.mem_range.1 (Finset.mem_of_mem_erase (hsub hm)))
          change _ ∈ (I []).refDom d
          simp [InputA.refDom, InputA.candOf, I, hd, w, this, codeOpt]
      | _ => simp [problemWith2, gdom, w]
    · rw [hcs] at hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd (hall _ (hc j (List.mem_range.1 hj))) hvP
      · simp only [existList, List.mem_flatMap, List.mem_map] at hc'
        obtain ⟨d, -, b, -, rfl⟩ := hc'
        simp [existG, G.eval, w]
  have hinj : Set.InjOn (fun s => F.map (w s)) ↑((Finset.range 18).erase j).powerset := by
    intro s hs t ht he
    have key : ∀ d ∈ (Finset.range 18).erase j, (d ∈ s ↔ d ∈ t) := by
      intro d hd
      obtain ⟨hdj, hd⟩ := Finset.mem_erase.1 hd
      have := List.map_inj_left.1 he (.ref d)
        (hF _ ⟨hin d (Finset.mem_range.1 hd) hdj, .inr ⟨c, hcm, hc d (Finset.mem_range.1 hd), _,
          hc j (List.mem_range.1 hj), hvP⟩⟩)
      simp only [w] at this; split at this <;> split at this <;> simp_all
    ext d
    exact ⟨fun h => (key d (Finset.mem_powerset.1 hs h)).1 h,
      fun h => (key d (Finset.mem_powerset.1 ht h)).2 h⟩
  have := (Finset.card_le_card_of_injOn _ hgood hinj).trans ((List.toFinset_card_le S).trans hle)
  rw [Finset.card_powerset, Finset.card_erase_of_mem (by simpa using hj)] at this
  simp at this

theorem refused : ∃ k, Setting.supplied.askWith Setting.supplied.default (ask []) =
    .refused (.allDeclined [(.evaluator, .resource "frontier states" k)]) := by
  have hv : validateSupplied (ask []) = none := by decide
  refine (supplied_answered_or_budget _ hv (Nat.zero_le _)).resolve_left ?_
  rintro ⟨v, h⟩
  obtain ⟨rt, hm, -, -, he⟩ := Setting.askWith_inherits h
  obtain rfl := List.mem_singleton.1 hm
  obtain ⟨vs, pos, lastPos, st, hp, hr⟩ := runPolar_run (I []) (AtomTable.decider ⟨0, []⟩) q 100000
  change suppliedExec (some 100000) 16 (ask []) = _ at he
  unfold suppliedExec at he
  rw [show runFamily (ask []).input (ask []).family (.polar (ask []).q) (some 100000) 16 = _ from
    runFamily_fixed hv 100000 16, hr] at he
  cases hd : (problem [] vs).run pos lastPos (some 100000) with
  | done F S ops mx => exact wide hp hd
  | exhausted i ops => rw [hd] at he; cases he

/-- At the default policy an answered supplied question can have the scope `notAnalysed` and its single
removal not run, the state budget refusing the comparison run. -/
theorem answered_notAnalysed : ∃ k, askSuppliedScoped (ask [.ff]) tags =
    ⟨.answered .noAdmissible .evaluator, .notAnalysed (.allDeclined [(.evaluator, .resource "frontier states" k)]),
      [(0, .notRun (.allDeclined [(.evaluator, .resource "frontier states" k)]))]⟩ := by
  obtain ⟨k, hk⟩ := refused
  refine ⟨k, ?_⟩
  have h1 : suppliedCatalogue.keep (ask [.ff]) (warrantedSet tags) = ask [] := rfl
  have h2 : suppliedCatalogue.keep (ask [.ff]) (allBut 0) = ask [] := rfl
  unfold askSuppliedScoped Setting.askScoped
  rw [reply]
  simp only [ScopeReport.mk.injEq, true_and]
  constructor
  · unfold Setting.scopeOf; rw [h1, hk]; rfl
  · change [(0, Setting.ablate suppliedCatalogue Setting.supplied.default (ask [.ff]) .noAdmissible 0)] = _
    unfold Setting.ablate; rw [h2, hk]

end Cascade.Answer.Scope.Converse.Examples.DefaultBudget
