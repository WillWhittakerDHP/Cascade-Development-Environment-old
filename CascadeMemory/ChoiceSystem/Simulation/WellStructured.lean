import CascadeMemory.ChoiceSystem.Predecessor.FiniteBranching
import CascadeMemory.ChoiceSystem.Simulation.HorizonOrder

/-!
# Choice systems with a finitely generated kernel

When a transitive relation is a simulation and finitely many viable states lie below all the viable ones,
viability of a start is certified by finitely many states (`mem_V_iff_exists_finset`).  If the relation,
admission, finite bases of choices and their finite response sets are computable too, viability is decidable
(`computablePred_mem_V`), and the generating states need not be known; refuting viability by a search needs no
relation (`ComputableBasis.rePred_not_mem_V`).  A well-quasi-order generates every set of states finitely
(`exists_finset_of_wellQuasiOrdered`), but only the kernel has to be so generated: equality serves whenever
the kernel is finite, however many states there are.

The horizon preorder is a compatible well-quasi-order whenever `V = L` and no response set is empty
(`hle_isSimAdm`, `wellQuasiOrdered_hle`), but comparing the adjoined self-loop with a state in it already asks
whether that state is in `L` (`hle_star_none_iff`): the relation has to be decidable independently of the
answer.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

section

variable {S C : Type} (M : ChoiceSys S C)

/-- `R` preserves admission, and for `R x y` with `x` admitted every enabled choice of `x` with
admitted responses is answered at `y`, an empty response set included. -/
def IsSimAdm (R : S → S → Prop) : Prop :=
  AdmPres M R ∧ ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c → M.resp x c ⊆ M.adm →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', ∃ x' ∈ M.resp x c, R x' y'

theorem hle_isSimAdm (hne : NoEmptyResp M) (h : V M = L M) : IsSimAdm M (hle M) :=
  ⟨hle_admPres M, fun x y hxy hx c hc hr =>
    hle_isSim_of_dichotomy M (.inr h) x y hxy hx c hc hr (hne x c hc)⟩

variable {M} {R : S → S → Prop}

theorem IsSimAdm.preserves_V (hR : IsSimAdm M R) {x y : S} (h : R x y) (hx : x ∈ V M) : y ∈ V M := by
  refine (P M).le_gfp (a := {y | ∃ x ∈ V M, R x y}) ?_ ⟨x, hx, h⟩
  rintro y ⟨x, hx, h⟩
  obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge hx
  obtain ⟨c', hc', h'⟩ := hR.2 x y h ha c hc (hr.trans (V_sub_adm M))
  exact ⟨hR.1 x y h ha, c', hc', fun y' hy' => let ⟨x', hx', h⟩ := h' y' hy'; ⟨x', hr hx', h⟩⟩

theorem IsSimAdm.subset_P_upperClosure (hR : IsSimAdm M R) (ht : ∀ x y z, R x y → R y z → R x z)
    {B : Set S} (hB : ∀ b ∈ B, b ∈ M.adm ∧ ∃ c, M.en b c ∧ ∀ t ∈ M.resp b c, ∃ b' ∈ B, R b' t) :
    {y | ∃ b ∈ B, R b y} ⊆ P M {y | ∃ b ∈ B, R b y} := by
  rintro y ⟨b, hb, hby⟩
  obtain ⟨ha, c, hc, hr⟩ := hB b hb
  obtain ⟨c', hc', h⟩ := hR.2 b y hby ha c hc fun t ht =>
    let ⟨b', hb', h⟩ := hr t ht; hR.1 b' t h (hB b' hb').1
  refine ⟨hR.1 b y hby ha, c', hc', fun y' hy' => ?_⟩
  obtain ⟨x', hx', h⟩ := h y' hy'
  obtain ⟨b', hb', h'⟩ := hr x' hx'
  exact ⟨b', hb', ht _ _ _ h' h⟩

theorem exists_finset_of_wellQuasiOrdered (hw : WellQuasiOrdered R) (A : Set S) :
    ∃ B : Finset S, (∀ b ∈ B, b ∈ A) ∧ ∀ v ∈ A, ∃ b ∈ B, R b v := by
  by_contra hn
  push Not at hn
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (· ∈ A) (fun x y => ¬ R x y) hn
  obtain ⟨m, n, hmn, h⟩ := hw f
  exact hf m n hmn h

theorem mem_V_iff_exists_finset (hR : IsSimAdm M R) (ht : ∀ x y z, R x y → R y z → R x z)
    (hV : ∃ B : Finset S, (∀ b ∈ B, b ∈ V M) ∧ ∀ v ∈ V M, ∃ b ∈ B, R b v) (s : S) :
    s ∈ V M ↔ ∃ B : Finset S, (∃ b ∈ B, R b s) ∧
      ∀ b ∈ B, b ∈ M.adm ∧ ∃ c, M.en b c ∧ ∀ t ∈ M.resp b c, ∃ b' ∈ B, R b' t := by
  constructor
  · intro hs
    obtain ⟨B, hBV, hB⟩ := hV
    refine ⟨B, hB s hs, fun b hb => ?_⟩
    obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge (hBV b hb)
    exact ⟨ha, c, hc, fun t ht => hB t (hr ht)⟩
  · exact fun ⟨B, hs, hB⟩ => (P M).le_gfp (hR.subset_P_upperClosure ht (B := B) hB) hs

end

section

variable {α β : Type} [Primcodable α] [Primcodable β] {p q : α → Prop}

private theorem comp {q : β → Prop} (hq : ComputablePred q) {f : α → β} (hf : Computable f) :
    ComputablePred fun a => q (f a) := by
  classical exact Computable.computablePred (hq.decide.comp hf)

private theorem and (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  classical
  refine Computable.computablePred ?_
  simpa using Primrec.and.to_comp.comp hp.decide hq.decide

private theorem ex {f : α → List β} (hf : Computable f) {q : α × β → Prop} (hq : ComputablePred q) :
    ComputablePred fun a => ∃ b ∈ f a, q (a, b) :=
  (computablePred_forall_mem hf hq.not).not.of_eq fun a => by simp

end

/-- Viability is decidable, uniformly in the system `e` and the start `s`, when the family has a computable
finite basis and a decidable transitive relation that is a simulation in the sense of `IsSimAdm` and under
which finitely many viable states lie below all of them, as they do under a well-quasi-order. -/
theorem computablePred_mem_V {M : ℕ → ChoiceSys ℕ ℕ} (B : ComputableBasis M) {r : ℕ → ℕ → ℕ → Prop}
    (hr : ComputablePred fun a : (ℕ × ℕ) × ℕ => r a.1.1 a.1.2 a.2)
    (hsim : ∀ e, IsSimAdm (M e) (r e)) (htrans : ∀ e x y z, r e x y → r e y z → r e x z)
    (hV : ∀ e, ∃ B : Finset ℕ, (∀ b ∈ B, b ∈ V (M e)) ∧ ∀ v ∈ V (M e), ∃ b ∈ B, r e b v) :
    ComputablePred fun a : ℕ × ℕ => a.2 ∈ V (M a.1) := by
  classical
  rw [ComputablePred.computable_iff_re_compl_re']
  refine ⟨?_, B.rePred_not_mem_V⟩
  rw [rePred_iff_exists_computablePred]
  · refine ⟨fun a w => (∃ b ∈ Denumerable.ofNat (List ℕ) w, r a.1 b a.2) ∧
      ∀ b ∈ Denumerable.ofNat (List ℕ) w, b ∈ (M a.1).adm ∧ ∃ c ∈ B.menu (a.1, b),
        ∀ t ∈ B.res ((a.1, b), c), ∃ b' ∈ Denumerable.ofNat (List ℕ) w, r a.1 b' t, ?_, fun a => ?_⟩
    · have hW : Computable fun x : (ℕ × ℕ) × ℕ => Denumerable.ofNat (List ℕ) x.2 :=
        (Computable.ofNat _).comp .snd
      have he : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2) :=
        (Primrec.fst.comp (Primrec.fst.comp .fst)).to_comp.pair .snd
      refine and (ex hW (q := fun x => r x.1.1.1 x.2 x.1.1.2) (comp hr (he.pair
        (Primrec.snd.comp (Primrec.fst.comp .fst)).to_comp))) (computablePred_forall_mem hW
        (q := fun x => x.2 ∈ (M x.1.1.1).adm ∧ ∃ c ∈ B.menu (x.1.1.1, x.2), ∀ t ∈ B.res ((x.1.1.1, x.2), c),
          ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.2, r x.1.1.1 b' t) (and (comp B.adm he) ?_))
      refine ex (B.computable_menu.comp he) (q := fun x => ∀ t ∈ B.res ((x.1.1.1.1, x.1.2), x.2),
        ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.1.2, r x.1.1.1.1 b' t) ?_
      refine computablePred_forall_mem (B.computable_res.comp ((he.comp .fst).pair .snd))
        (q := fun x => ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.1.1.2, r x.1.1.1.1.1 b' x.2) ?_
      have h3 : Primrec fun x : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => x.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp .fst)
      exact ex (hW.comp h3.to_comp) (q := fun x => r x.1.1.1.1.1.1 x.2 x.1.2) (comp hr
        (((Primrec.fst.comp (Primrec.fst.comp (h3.comp .fst))).to_comp.pair .snd).pair
          (Computable.snd.comp .fst)))
    · rw [mem_V_iff_exists_finset (hsim a.1) (htrans a.1) (hV a.1)]
      constructor
      · rintro ⟨A, hs, hB⟩
        refine ⟨Encodable.encode A.toList, ?_⟩
        simp only [Denumerable.ofNat_encode, Finset.mem_toList]
        refine ⟨hs, fun b hb => ⟨(hB b hb).1, ?_⟩⟩
        obtain ⟨-, c, hc, h⟩ := hB b hb
        obtain ⟨c', hc', hcc⟩ := B.basis _ _ _ hc
        exact ⟨c', hc', fun t ht => h t (hcc ((B.mem_res _ _ _ hc' t).1 ht))⟩
      · rintro ⟨w, hs, hB⟩
        refine ⟨(Denumerable.ofNat (List ℕ) w).toFinset, by simpa using hs, fun b hb => ?_⟩
        obtain ⟨hba, c, hc, h⟩ := hB b (List.mem_toFinset.1 hb)
        exact ⟨hba, c, B.enabled _ _ _ hc, fun t ht => by simpa using h t ((B.mem_res _ _ _ hc t).2 ht)⟩

end Cascade.ChoiceSystem.Simulation
