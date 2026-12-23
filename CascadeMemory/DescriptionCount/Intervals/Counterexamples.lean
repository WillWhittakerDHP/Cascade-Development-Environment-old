import CascadeMemory.DescriptionCount.Intervals.GraftClosure

/-!
# Limits of the interval criteria

* Dropping the global guard adds only the vacuous case: if `globalGuard I = false` there is no admissible world, so
  there are no possible counts (`possibleCount_empty_of_not_globalGuard`).
* Flip-connected does not imply graft-closed: `{00, 01, 11}` (`chain`, `flipConnected_not_imp_graftClosed`).
* Nor for realizable sets: `Iimp` has two descriptions, each the Gas bearer or nothing, and the constraint "if
  description 0 denotes, description 1 denotes".  Its realizable set for `inGas` is exactly `{00, 01, 11}`:
  flip-connected, so with gap-free counts, and not graft-closed (`imp_flipConnected_not_graftClosed`).
* The formula must be unary in `possibleCount_ordConnected_of_free`: in `Ishared` two descriptions share one bearer, and
  the possible counts of the attribute `attrTrue` are `0` and `2` (`possibleCount_shared_attr`).
-/

namespace Cascade.DescriptionCount.Intervals.Counterexamples

open _root_.Cascade _root_.Cascade.Answer _root_.Cascade.DescriptionCount
open _root_.Cascade.DescriptionCount.Examples
open Intervals Realizable
open _root_.Cascade.Support.Relevance (GraftClosed)

theorem possibleCount_empty_of_not_globalGuard (I : Input) (φ : Fml) (hg : globalGuard I = false) :
    {k | PossibleCount I φ k} = ∅ := by
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨W, hW, _⟩
  exact noAdmissible_of_globalGuard_false hg ⟨W, hW⟩

theorem possibleCount_shared_attr :
    freeFamily Ishared = true ∧ Ishared.org.H.acyclicCheck = true ∧ uf attrTrue = false ∧
      (∀ k, PossibleCount Ishared attrTrue k ↔ k = 0 ∨ k = 2) ∧
        ¬ {k | PossibleCount Ishared attrTrue k}.OrdConnected := by
  have hf : freeFamily Ishared = true := by decide
  have val (W : World) (hW : Admissible Ishared W) :
      countOf Ishared attrTrue W = if W.val 0 0 = true then 2 else 0 := by
    have h0 : W.ref 0 = some 0 := (two_descriptions_one_bearer.2 W hW).1
    have h1 : W.ref 1 = some 0 := (two_descriptions_one_bearer.2 W hW).2
    simp only [countOf, Ishared, cntR, attrTrue, fsem, Tm.eval, show List.range 2 = [0, 1] from rfl]
    cases h : W.val 0 0 <;> simp [h0, h1, h]
  have adm (b : Bool) : Admissible Ishared ⟨fun d => if d < 2 then some 0 else none, fun _ => true, fun _ _ => b⟩ := by
    refine (admissible_freeFamily_iff hf _).2 ⟨fun d => ?_, fun _ _ _ _ => rfl⟩
    match d with
    | 0 | 1 => exact List.mem_singleton_self _
    | d + 2 => simp [Input.candOf, Ishared]
  have key (k : ℕ) : PossibleCount Ishared attrTrue k ↔ k = 0 ∨ k = 2 := by
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [val W hW]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, adm false, val _ (adm false)⟩
      · exact ⟨_, adm true, val _ (adm true)⟩
  refine ⟨hf, by decide, by decide, key, fun h => ?_⟩
  have := (key 1).1 (h.out ((key 0).2 (.inl rfl)) ((key 2).2 (.inr rfl)) ⟨by decide, by decide⟩)
  omega

/-- The set `{00, 01, 11}`. -/
def chain : Set (Fin 2 → Bool) := {![false, false], ![false, true], ![true, true]}

theorem chain_flipConnected : FlipConnected chain := by
  have a01 : FlipAdj chain ![false, false] ![false, true] :=
    ⟨by simp [chain], by simp [chain], 1, by decide⟩
  have a12 : FlipAdj chain ![false, true] ![true, true] :=
    ⟨by simp [chain], by simp [chain], 0, by decide⟩
  have sym : ∀ v w, FlipAdj chain v w → FlipAdj chain w v :=
    fun v w ⟨hv, hw, i, hi⟩ => ⟨hw, hv, i, fun j hj => (hi j hj).symm⟩
  have p01 := Relation.ReflTransGen.single (r := FlipAdj chain) a01
  have p12 := Relation.ReflTransGen.single (r := FlipAdj chain) a12
  have p02 := p01.trans p12
  haveI : Std.Symm (FlipAdj chain) := ⟨sym⟩
  have r := fun {a b} (h : Relation.ReflTransGen (FlipAdj chain) a b) => Std.Symm.symm _ _ h
  intro v hv w hw
  simp only [chain, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first
    | exact Relation.ReflTransGen.refl
    | exact p01 | exact p12 | exact p02 | exact r p01 | exact r p12 | exact r p02

theorem chain_not_graftClosed : ¬ GraftClosed chain := by
  intro h
  have := h ![false, false] (by simp [chain]) ![true, true] (by simp [chain]) 0
  have e : Function.update ![false, false] (0 : Fin 2) ((![true, true] : Fin 2 → Bool) 0) =
      ![true, false] := by
    funext j; fin_cases j <;> rfl
  rw [e] at this
  simp only [chain, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h <;> have := congrFun h 0 <;> simp at this
  all_goals (have := congrFun h 1; simp at this)

theorem flipConnected_not_imp_graftClosed :
    ∃ S : Set (Fin 2 → Bool), FlipConnected S ∧ ¬ GraftClosed S :=
  ⟨chain, chain_flipConnected, chain_not_graftClosed⟩

/-! ### An input whose realizable set is `chain` -/

/-- Two descriptions, each the Gas bearer or nothing; if description 0 denotes, so does 1. -/
def Iimp : Input :=
  ⟨2, [[some 0, none], [some 0, none]], heaterOrg, [], [],
    [.or (.not (.denotes (.d 0))) (.denotes (.d 1))], []⟩

theorem acyclic_imp : Iimp.org.H.acyclicCheck = «true» := by decide

def mkW (a b : Bool) : World :=
  ⟨fun d => if d = 0 then (if a then some 0 else none)
    else if d = 1 then (if b then some 0 else none) else none, fun _ => true, fun _ _ => false⟩

theorem adm_mkW (a b : Bool) (hab : a = true → b = true) : Admissible Iimp (mkW a b) := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · unfold Input.candOf
    by_cases hd : d < Iimp.nDesc
    · have : d = 0 ∨ d = 1 := by simp [Iimp] at hd; omega
      rcases this with rfl | rfl <;> cases a <;> cases b <;> decide
    · have hd0 : d ≠ 0 := by intro h; subst h; exact hd (by decide)
      have hd1 : d ≠ 1 := by intro h; subst h; exact hd (by decide)
      simp [hd, mkW, hd0, hd1]
  · intro c hc
    simp only [Iimp, List.mem_singleton] at hc
    subst hc
    cases a <;> cases b <;> simp_all [fsem, Tm.eval, mkW]
  · intro r hr; simp [Iimp] at hr

theorem satVec_mkW (a b : Bool) : satVec Iimp inGas (mkW a b) = ![a, b] := by
  funext x
  rw [satVec_eq_uev acyclic_imp uf_inGas]
  fin_cases x <;> cases a <;> cases b <;> decide

theorem satVec_not_10 (W : World) (hW : Admissible Iimp W) :
    satVec Iimp inGas W ≠ ![true, false] := by
  intro h
  have h0 : uev heaterOrg (W.ref 0) inGas = «true» := by
    have := congrFun h ⟨0, by decide⟩
    rw [satVec_eq_uev acyclic_imp uf_inGas] at this; exact this
  have h1 : uev heaterOrg (W.ref 1) inGas = «false» := by
    have := congrFun h ⟨1, by decide⟩
    rw [satVec_eq_uev acyclic_imp uf_inGas] at this; exact this
  have d0 := hW.dom 0
  have d1 := hW.dom 1
  have e0 : Iimp.candOf 0 = [some 0, none] := by decide
  have e1 : Iimp.candOf 1 = [some 0, none] := by decide
  rw [e0] at d0; rw [e1] at d1
  have hcons := hW.cons _ (List.mem_singleton_self _)
  simp only [fsem, Tm.eval] at hcons
  simp only [List.mem_cons, List.not_mem_nil, or_false] at d0 d1
  rcases d0 with d0 | d0 <;> rcases d1 with d1 | d1 <;> rw [d0, d1] at hcons <;>
    simp_all <;> revert h0 h1 <;> decide

theorem realizable_imp : realizable Iimp inGas = chain := by
  ext v
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hn := satVec_not_10 W hW
    simp only [chain, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert hn
    generalize satVec Iimp inGas W = u
    intro hn
    have : ∀ u : Fin 2 → Bool, u ≠ ![true, false] →
        u = ![false, false] ∨ u = ![false, true] ∨ u = ![true, true] := by decide
    exact this u hn
  · intro hv
    simp only [chain, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨mkW false false, adm_mkW _ _ (by simp), satVec_mkW _ _⟩
    · exact ⟨mkW false true, adm_mkW _ _ (by simp), satVec_mkW _ _⟩
    · exact ⟨mkW true true, adm_mkW _ _ (by simp), satVec_mkW _ _⟩

theorem imp_flipConnected_not_graftClosed :
    FlipConnected (realizable Iimp inGas) ∧ ¬ GraftClosed (realizable Iimp inGas) ∧
      {k | PossibleCount Iimp inGas k}.OrdConnected := by
  rw [realizable_imp]
  refine ⟨chain_flipConnected, chain_not_graftClosed, ?_⟩
  apply possibleCount_ordConnected_of_flipConnected
  rw [realizable_imp]; exact chain_flipConnected

end Cascade.DescriptionCount.Intervals.Counterexamples
