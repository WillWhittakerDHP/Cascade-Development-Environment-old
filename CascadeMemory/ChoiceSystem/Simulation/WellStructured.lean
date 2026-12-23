import CascadeMemory.ChoiceSystem.Predecessor.Computable
import CascadeMemory.ChoiceSystem.Simulation.HorizonOrder

/-!
# Choice systems with a compatible well-quasi-order

When a transitive well-quasi-order is a simulation, viability of a start is certified by finitely many
states (`mem_V_iff_exists_finset`).  If the order, admission, finite bases of choices and their finite
response sets are computable too, viability is decidable (`computablePred_mem_V`).  The horizon preorder
is such an order whenever `V = L` and no response set is empty (`hle_isSimAdm`, `wellQuasiOrdered_hle`),
but comparing the adjoined self-loop with a state in it already asks whether that state is in `L`
(`hle_star_none_iff`): the order has to be decidable independently of the answer.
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

theorem mem_V_iff_exists_finset (hR : IsSimAdm M R) (ht : ∀ x y z, R x y → R y z → R x z)
    (hw : WellQuasiOrdered R) (s : S) : s ∈ V M ↔ ∃ B : Finset S, (∃ b ∈ B, R b s) ∧
      ∀ b ∈ B, b ∈ M.adm ∧ ∃ c, M.en b c ∧ ∀ t ∈ M.resp b c, ∃ b' ∈ B, R b' t := by
  constructor
  · intro hs
    obtain ⟨B, hBV, hB⟩ : ∃ B : Finset S, (∀ b ∈ B, b ∈ V M) ∧ ∀ v ∈ V M, ∃ b ∈ B, R b v := by
      by_contra hn
      push Not at hn
      obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (· ∈ V M) (fun x y => ¬ R x y) hn
      obtain ⟨m, n, hmn, h⟩ := hw f
      exact hf m n hmn h
    refine ⟨B, hB s hs, fun b hb => ?_⟩
    obtain ⟨ha, c, hc, hr⟩ := (P M).map_gfp.ge (hBV b hb)
    exact ⟨ha, c, hc, fun t ht => hB t (hr ht)⟩
  · rintro ⟨B, hs, hB⟩
    refine (P M).le_gfp (a := {y | ∃ b ∈ B, R b y}) ?_ hs
    rintro y ⟨b, hb, hby⟩
    obtain ⟨ha, c, hc, hr⟩ := hB b hb
    obtain ⟨c', hc', h⟩ := hR.2 b y hby ha c hc fun t ht =>
      let ⟨b', hb', h⟩ := hr t ht; hR.1 b' t h (hB b' hb').1
    refine ⟨hR.1 b y hby ha, c', hc', fun y' hy' => ?_⟩
    obtain ⟨x', hx', h⟩ := h y' hy'
    obtain ⟨b', hb', h'⟩ := hr x' hx'
    exact ⟨b', hb', ht _ _ _ h' h⟩

end

theorem computablePred_forall_mem {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) {q : α × β → Prop} (hq : ComputablePred q) :
    ComputablePred fun a => ∀ b ∈ f a, q (a, b) := by
  classical
  have hstep : Computable₂ fun (a : α) (p : ℕ × Bool) =>
      p.2 && (Option.casesOn ((f a)[p.1]?) true fun b => decide (q (a, b)) : Bool) :=
    Primrec.and.to_comp.comp (Computable.snd.comp .snd) (Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp .fst) (Computable.fst.comp .snd)) (.const true)
      (hq.decide.comp ((Computable.fst.comp .fst).pair .snd)))
  refine Computable.computablePred ((Computable.nat_rec (Computable.list_length.comp hf)
    (.const true) hstep).of_eq fun a => ?_)
  have key : ∀ n, (Nat.rec true (fun k r => r && (Option.casesOn ((f a)[k]?) true
      fun b => decide (q (a, b)) : Bool)) n : Bool) = true ↔ ∀ k < n, ∀ b, (f a)[k]? = some b → q (a, b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Bool.and_eq_true, ih, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
      cases (f a)[n]? <;> simp
  rw [Bool.eq_iff_iff, key, decide_eq_true_iff]
  constructor
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    exact h k hk _ (List.getElem?_eq_getElem hk)
  · exact fun h k _ b hb => h b (List.mem_of_getElem? hb)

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

private theorem or (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a := (and hp.not hq.not).not.of_eq fun a => by tauto

private theorem ex {f : α → List β} (hf : Computable f) {q : α × β → Prop} (hq : ComputablePred q) :
    ComputablePred fun a => ∃ b ∈ f a, q (a, b) :=
  (computablePred_forall_mem hf hq.not).not.of_eq fun a => by simp

end

/-- Viability is decidable, uniformly in the system `e` and the start `s`, when these are computable:
admission, a list `menu` of enabled choices at `s` that serve for all, a list `res` of the responses to
each of them, and a transitive well-quasi-order that is a simulation in the sense of `IsSimAdm`. -/
theorem computablePred_mem_V {M : ℕ → ChoiceSys ℕ ℕ} {r : ℕ → ℕ → ℕ → Prop} {menu : ℕ × ℕ → List ℕ}
    {res : (ℕ × ℕ) × ℕ → List ℕ} (hadm : ComputablePred fun a : ℕ × ℕ => a.2 ∈ (M a.1).adm)
    (hr : ComputablePred fun a : (ℕ × ℕ) × ℕ => r a.1.1 a.1.2 a.2)
    (hmenu : Computable menu) (hres : Computable res)
    (henabled : ∀ e s, ∀ b ∈ menu (e, s), (M e).en s b)
    (hbasis : ∀ e s c, (M e).en s c → ∃ b ∈ menu (e, s), (M e).resp s b ⊆ (M e).resp s c)
    (hmem : ∀ e s, ∀ b ∈ menu (e, s), ∀ t, t ∈ res ((e, s), b) ↔ t ∈ (M e).resp s b)
    (hsim : ∀ e, IsSimAdm (M e) (r e)) (htrans : ∀ e x y z, r e x y → r e y z → r e x z)
    (hwqo : ∀ e, WellQuasiOrdered (r e)) :
    ComputablePred fun a : ℕ × ℕ => a.2 ∈ V (M a.1) := by
  classical
  have hL : ∀ e, V (M e) = L (M e) := fun e => V_eq_L_of_finiteBasis _ fun s _ =>
    ⟨(menu (e, s)).toFinset, by simpa using henabled e s, by simpa using hbasis e s⟩
  rw [ComputablePred.computable_iff_re_compl_re']
  constructor <;> rw [rePred_iff_exists_computablePred]
  · refine ⟨fun a w => (∃ b ∈ Denumerable.ofNat (List ℕ) w, r a.1 b a.2) ∧
      ∀ b ∈ Denumerable.ofNat (List ℕ) w, b ∈ (M a.1).adm ∧ ∃ c ∈ menu (a.1, b),
        ∀ t ∈ res ((a.1, b), c), ∃ b' ∈ Denumerable.ofNat (List ℕ) w, r a.1 b' t, ?_, fun a => ?_⟩
    · have hW : Computable fun x : (ℕ × ℕ) × ℕ => Denumerable.ofNat (List ℕ) x.2 :=
        (Computable.ofNat _).comp .snd
      have he : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ => (x.1.1.1, x.2) :=
        (Primrec.fst.comp (Primrec.fst.comp .fst)).to_comp.pair .snd
      refine and (ex hW (q := fun x => r x.1.1.1 x.2 x.1.1.2) (comp hr (he.pair
        (Primrec.snd.comp (Primrec.fst.comp .fst)).to_comp))) (computablePred_forall_mem hW
        (q := fun x => x.2 ∈ (M x.1.1.1).adm ∧ ∃ c ∈ menu (x.1.1.1, x.2), ∀ t ∈ res ((x.1.1.1, x.2), c),
          ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.2, r x.1.1.1 b' t) (and (comp hadm he) ?_))
      refine ex (hmenu.comp he) (q := fun x => ∀ t ∈ res ((x.1.1.1.1, x.1.2), x.2),
        ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.1.2, r x.1.1.1.1 b' t) ?_
      refine computablePred_forall_mem (hres.comp ((he.comp .fst).pair .snd))
        (q := fun x => ∃ b' ∈ Denumerable.ofNat (List ℕ) x.1.1.1.2, r x.1.1.1.1.1 b' x.2) ?_
      have h3 : Primrec fun x : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => x.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp .fst)
      exact ex (hW.comp h3.to_comp) (q := fun x => r x.1.1.1.1.1.1 x.2 x.1.2) (comp hr
        (((Primrec.fst.comp (Primrec.fst.comp (h3.comp .fst))).to_comp.pair .snd).pair
          (Computable.snd.comp .fst)))
    · rw [mem_V_iff_exists_finset (hsim a.1) (htrans a.1) (hwqo a.1)]
      constructor
      · rintro ⟨B, hs, hB⟩
        refine ⟨Encodable.encode B.toList, ?_⟩
        simp only [Denumerable.ofNat_encode, Finset.mem_toList]
        refine ⟨hs, fun b hb => ⟨(hB b hb).1, ?_⟩⟩
        obtain ⟨-, c, hc, h⟩ := hB b hb
        obtain ⟨c', hc', hcc⟩ := hbasis _ _ _ hc
        exact ⟨c', hc', fun t ht => h t (hcc ((hmem _ _ _ hc' t).1 ht))⟩
      · rintro ⟨w, hs, hB⟩
        refine ⟨(Denumerable.ofNat (List ℕ) w).toFinset, by simpa using hs, fun b hb => ?_⟩
        obtain ⟨hba, c, hc, h⟩ := hB b (List.mem_toFinset.1 hb)
        exact ⟨hba, c, henabled _ _ _ hc, fun t ht => by simpa using h t ((hmem _ _ _ hc t).2 ht)⟩
  · let K : ℕ → List (ℕ × ℕ) → ℕ × ℕ → Prop := fun e W p => p.1 ∉ (M e).adm ∨
      ∀ c ∈ menu (e, p.1), ∃ t ∈ res ((e, p.1), c), ∃ q ∈ W, q.1 = t ∧ q.2 < p.2
    have hK : ∀ e W W' p, W ⊆ W' → K e W p → K e W' p := fun e W W' p h => Or.imp_right fun H c hc =>
      let ⟨t, ht, q, hq, h'⟩ := H c hc; ⟨t, ht, q, h hq, h'⟩
    refine ⟨fun a w => (∃ p ∈ Denumerable.ofNat (List (ℕ × ℕ)) w, p.1 = a.2) ∧
      ∀ p ∈ Denumerable.ofNat (List (ℕ × ℕ)) w, K a.1 (Denumerable.ofNat (List (ℕ × ℕ)) w) p,
      ?_, fun ⟨e, s⟩ => ?_⟩
    · have hW : Computable fun x : (ℕ × ℕ) × ℕ => Denumerable.ofNat (List (ℕ × ℕ)) x.2 :=
        (Computable.ofNat _).comp .snd
      have he : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ × ℕ => (x.1.1.1, x.2.1) :=
        (Primrec.fst.comp (Primrec.fst.comp .fst)).to_comp.pair (Computable.fst.comp .snd)
      refine and (ex hW (q := fun x => x.2.1 = x.1.1.2) (comp (q := fun a : ℕ × ℕ => a.1 = a.2)
        Primrec.eq.computablePred ((Primrec.fst.comp .snd).pair (Primrec.snd.comp
        (Primrec.fst.comp .fst))).to_comp)) (computablePred_forall_mem hW
        (q := fun x => K x.1.1.1 (Denumerable.ofNat (List (ℕ × ℕ)) x.1.2) x.2)
        (or (comp hadm he).not ?_))
      refine computablePred_forall_mem (hmenu.comp he) (q := fun x => ∃ t ∈ res ((x.1.1.1.1, x.1.2.1), x.2),
        ∃ q ∈ Denumerable.ofNat (List (ℕ × ℕ)) x.1.1.2, q.1 = t ∧ q.2 < x.1.2.2) ?_
      refine ex (hres.comp ((he.comp .fst).pair .snd)) (q := fun x =>
        ∃ q ∈ Denumerable.ofNat (List (ℕ × ℕ)) x.1.1.1.2, q.1 = x.2 ∧ q.2 < x.1.1.2.2) ?_
      have h2 : Primrec fun x : (((((ℕ × ℕ) × ℕ) × ℕ × ℕ) × ℕ) × ℕ) => x.1.1 := Primrec.fst.comp .fst
      exact ex (hW.comp (Primrec.fst.comp h2).to_comp) (q := fun x => x.2.1 = x.1.2 ∧ x.2.2 < x.1.1.1.2.2)
        (and (comp (q := fun a : ℕ × ℕ => a.1 = a.2) Primrec.eq.computablePred
          ((Primrec.fst.comp .snd).pair (Primrec.snd.comp .fst)).to_comp)
          (comp (q := fun a : ℕ × ℕ => a.1 < a.2) Primrec.nat_lt.computablePred
          ((Primrec.snd.comp .snd).pair (Primrec.snd.comp (Primrec.snd.comp (h2.comp .fst)))).to_comp))
    · constructor
      · intro hs
        have key : ∀ n s, s ∉ iter (M e) n → ∃ W, (s, n) ∈ W ∧ ∀ p ∈ W, K e W p := by
          intro n
          induction n with
          | zero => exact fun s hs => ⟨[(s, 0)], by simp, by simpa using .inl hs⟩
          | succ n ih =>
            intro s hs
            by_cases ha : s ∈ (M e).adm
            · have := fun c hc => (not_mem_P_iff (M e) ha).1 hs c (henabled e s c hc)
              choose! t ht hn using this
              choose! W hW hWK using ih
              refine ⟨(s, n + 1) :: (menu (e, s)).flatMap fun c => W (t c), by simp, fun p hp => ?_⟩
              obtain rfl | hp := List.mem_cons.1 hp
              · exact .inr fun c hc => ⟨t c, (hmem _ _ _ hc _).2 (ht c hc), (t c, n),
                  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hW _ (hn c hc)⟩), rfl,
                  n.lt_succ_self⟩
              · obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
                exact hK e _ _ p (fun q hq => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hq⟩))
                  (hWK _ (hn c hc) p hp)
            · exact ⟨[(s, n + 1)], by simp, by simpa using .inl ha⟩
        simp only [hL, mem_L_iff, not_forall] at hs
        obtain ⟨n, hn⟩ := hs
        obtain ⟨W, hW, h⟩ := key n s hn
        exact ⟨Encodable.encode W, by simpa only [Denumerable.ofNat_encode] using ⟨⟨_, hW, rfl⟩, h⟩⟩
      · rintro ⟨w, ⟨p, hp, rfl⟩, h⟩
        have key : ∀ n, ∀ p ∈ Denumerable.ofNat (List (ℕ × ℕ)) w, p.2 = n → p.1 ∉ V (M e) := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            rintro p hp rfl hV
            obtain ⟨ha, c, hc, hr⟩ := (P (M e)).map_gfp.ge hV
            obtain ⟨b, hb, hbc⟩ := hbasis _ _ _ hc
            obtain ⟨t, ht, q, hq, rfl, hlt⟩ := (h p hp).resolve_left (not_not.2 ha) b hb
            exact ih _ hlt q hq rfl (hr (hbc ((hmem _ _ _ hb _).1 ht)))
        exact key _ p hp rfl

end Cascade.ChoiceSystem.Simulation
