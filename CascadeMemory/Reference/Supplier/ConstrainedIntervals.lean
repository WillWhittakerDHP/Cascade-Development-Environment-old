import Cascade.Language.Horn
import Cascade.Reference.Varying

/-!
# Reference questions over an interval of suppliers with correlated entries

`AtomInterval.constrained V Cs` is the family of the suppliers in the interval `V` that satisfy ground clauses
between (key, bearer) entries.  Let `pol` orient the structural keys occurring in the constraints of the input
and in the condition of an answer (`KeyOriented`; other symbols may occur both ways).  That answer is then
possible over a family of suppliers iff it is possible over a given subfamily, whenever every member of the
family lies below some member of the subfamily along `pol` (`possibleAnsOver_iff_of_cofinal`).

* Dual Horn clauses with a common solution: one supplier decides, the meet along the opposite orientation
  (`AtomInterval.possibleAnsOver_iff_of_dualHorn`).
* Implications, none leading from `pol = true` to `pol = false`: the family is nonempty iff the closure of the
  known entries is possible (`AtomInterval.constrained_implications_nonempty_iff`), and then the constructed
  upper supplier decides (`AtomInterval.possibleAnsOver_iff_of_upward`).
* Constraints without one deciding member, such as exclusive alternatives: the maximal members along
  `pol` are such a subfamily, since an interval has finitely many possible entries.
-/

set_option autoImplicit false

namespace Cascade.Language

/-- Satisfaction is carried from `I` to `J` when `J` has every tuple of `I` for the symbols occurring
positively and `I` every tuple of `J` for those occurring negatively. -/
theorem sat_mono_of_occ {σ : Signature} {E : Type} : ∀ {I J : Interp σ E}, I.dom = J.dom → I.const = J.const →
    ∀ (φ : Formula σ) (ρ : Assign E), (∀ r ∈ φ.occ true, ∀ es, I.holds r es → J.holds r es) →
      (∀ r ∈ φ.occ false, ∀ es, J.holds r es → I.holds r es) → sat I ρ φ → sat J ρ φ
  | _, _, _, _, .tt, _, _, _, h | _, _, _, _, .ff, _, _, _, h => h
  | _, _, hd, hc, .not φ, ρ, h1, h2, h => fun h' => h (sat_mono_of_occ hd.symm hc.symm φ ρ h2 h1 h')
  | _, _, hd, hc, .and φ ψ, ρ, h1, h2, h =>
    have h1 := List.forall_mem_append.1 h1; have h2 := List.forall_mem_append.1 h2
    ⟨sat_mono_of_occ hd hc φ ρ h1.1 h2.1 h.1, sat_mono_of_occ hd hc ψ ρ h1.2 h2.2 h.2⟩
  | _, _, hd, hc, .or φ ψ, ρ, h1, h2, h =>
    have h1 := List.forall_mem_append.1 h1; have h2 := List.forall_mem_append.1 h2
    h.imp (sat_mono_of_occ hd hc φ ρ h1.1 h2.1) (sat_mono_of_occ hd hc ψ ρ h1.2 h2.2)
  | _, _, _, hc, .rel r ts, ρ, h1, _, ⟨es, hes, h⟩ =>
    ⟨es, evalList_congr hc ρ ts ▸ hes, h1 r (by simp [Formula.occ]) es h⟩
  | _, _, _, hc, .eq t u, ρ, _, _, h => by simpa only [sat, eval_congr hc ρ] using h
  | _, _, hd, hc, .ex _ _ φ, _, h1, h2, ⟨e, he, h⟩ => ⟨e, hd ▸ he, sat_mono_of_occ hd hc φ _ h1 h2 h⟩
  | _, _, hd, hc, .all _ _ φ, _, h1, h2, h => fun e he =>
    sat_mono_of_occ hd hc φ _ h1 h2 (h e (hd ▸ he))

/-- The condition under which a polar question has a given answer. -/
def Question.condOf {σ : Signature} (q : Question σ) : Ans → Formula σ
  | .yes => q.yesCond
  | .no => q.noCond
  | .inapplicable => q.inapCond

end Cascade.Language

namespace Cascade.Reference
open Language Language.Referential

/-- One sort of bearers, and a unary symbol for each structural key. -/
abbrev keySig : Signature := ⟨Unit, Key, fun _ => [()]⟩

/-- Every bearer exists and names itself; no entry holds. -/
def keyBase : Interp keySig ℕ := ⟨fun _ => Set.univ, some, fun _ _ => False⟩

/-- The supplier that holds the entries of an interpretation of the keys. -/
def Atoms.ofInterp (J : Interp keySig ℕ) : Atoms := .ofHolds fun k b => J.holds k [b]

/-- The entries of a supplier, as an extent of the keys. -/
def Atoms.extent (A : Atoms) : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ A.holds k b

/-- The symbol of a structural key in the reference signature. -/
def Key.rel : Key → RefRel
  | .constituent X => .constituent X
  | .member X => .member X
  | .inComponent X c => .inComponent X c
  | .reaches Y ℓ => .reaches Y ℓ

/-- `pol` orients the structural keys of the formula; the other symbols may occur with either polarity. -/
def KeyOriented (pol : Key → Bool) (φ : Formula refSig) : Prop :=
  ∀ k : Key, (k.rel ∈ φ.occ true → pol k = true) ∧ (k.rel ∈ φ.occ false → pol k = false)

theorem refHolds_cases (r : RefRel) : (∃ k : Key, r = k.rel) ∨ ∀ A A' W, refHolds A W r = refHolds A' W r := by
  cases r with
  | constituent X => exact .inl ⟨.constituent X, rfl⟩
  | member X => exact .inl ⟨.member X, rfl⟩
  | inComponent X c => exact .inl ⟨.inComponent X c, rfl⟩
  | reaches Y ℓ => exact .inl ⟨.reaches Y ℓ, rfl⟩
  | _ => exact .inr fun _ _ _ => by funext es; unfold refHolds; split <;> simp_all

theorem refHolds_rel (A : Atoms) (W : World) (k : Key) (es : List RefElem) :
    refHolds A W k.rel es ↔ ∃ b, es = [.bearer b] ∧ A.holds k b := by
  cases k <;> rcases es with _ | ⟨_ | _, _ | _⟩ <;> simp [Key.rel, refHolds, Atoms.holds]

variable {pol : Key → Bool} {I : InputA} {q : Question} {a : Ans}

theorem sat_refInterp_mono {J T : Interp keySig ℕ} (h : PolLE pol J T) {φ : Formula refSig}
    (hφ : KeyOriented pol φ) (W : World) (n : ℕ) :
    sat (refInterp (.ofInterp J) W n) Assign.empty φ → sat (refInterp (.ofInterp T) W n) Assign.empty φ := by
  refine sat_mono_of_occ (I := refInterp (.ofInterp J) W n)
    (J := refInterp (.ofInterp T) W n) rfl rfl φ _ (fun r hr es => ?_) fun r hr es => ?_
  all_goals
    obtain ⟨k, rfl⟩ | h' := refHolds_cases r
    · simp only [refInterp, refHolds_rel, Atoms.ofInterp, Atoms.holds_ofHolds]
      refine Exists.imp fun b => And.imp_right ?_
      first
        | exact h.up k ((hφ k).1 hr) [b]
        | exact h.down k ((hφ k).2 hr) [b]
    · exact (congrFun (h' _ _ W) es).mp

theorem possibleAnsOver_iff_of_cofinal {F G : Set (Interp keySig ℕ)} (hG : G ⊆ F)
    (hcof : ∀ J ∈ F, ∃ T ∈ G, PolLE pol J T) (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (Atoms.ofInterp '' F) I q a ↔ PossibleAnsOver (Atoms.ofInterp '' G) I q a := by
  have hans (J : Interp refSig RefElem) :
      (translateQ I.laws q).answer J = a ↔ sat J Assign.empty ((translateQ I.laws q).condOf a) := by
    have := (translateQ I.laws q).answer_eq_iff_cond J
    cases a
    exacts [this.1, this.2.1, this.2.2]
  constructor
  · rintro ⟨_, ⟨J, hJ, rfl⟩, W, hW, ha⟩
    obtain ⟨T, hT, hle⟩ := hcof J hJ
    refine ⟨_, ⟨T, hT, rfl⟩, W, ⟨hW.dom, hW.exist, fun c hc => ?_, hW.rep⟩, ?_⟩
    · exact fsemA_iff_sat _ _ |>.2 (sat_refInterp_mono hle (hcons c hc) W _ (fsemA_iff_sat _ _ |>.1 (hW.cons c hc)))
    · rw [answerOfA_eq, hans] at ha ⊢
      exact sat_refInterp_mono hle hq W _ ha
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    exact ⟨_, ⟨T, hG hT, rfl⟩, h⟩

namespace AtomInterval
variable (V : AtomInterval)

/-- The known entries, as an extent of the keys. -/
def lo : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ (k, b) ∈ V.known

/-- The possible entries, as an extent of the keys. -/
def up : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ (k, b) ∈ V.possible

/-- The suppliers of the interval that satisfy every clause. -/
def constrained (Cs : Set (Clause keySig ℕ)) : Set Atoms := {A ∈ V.family | ∀ c ∈ Cs, c.Holds A.extent}

variable {V} {Cs : Set (Clause keySig ℕ)} {K : Set (Implication keySig ℕ)}

theorem constrained_eq : V.constrained Cs = Atoms.ofInterp '' Clause.family keyBase V.lo V.up Cs := by
  ext A
  constructor
  · rintro ⟨⟨hlo, hup⟩, hC⟩
    refine ⟨{ keyBase with holds := A.extent }, ⟨⟨rfl, rfl, ?_, ?_⟩, hC⟩, Atoms.ext_holds fun k b => ?_⟩
    · rintro k _ ⟨b, rfl, h⟩; exact ⟨b, rfl, hlo _ h⟩
    · rintro k _ ⟨b, rfl, h⟩; exact ⟨b, rfl, hup k b h⟩
    · simp [Atoms.ofInterp, Atoms.extent]
  · rintro ⟨J, ⟨⟨-, -, hlo, hup⟩, hC⟩, rfl⟩
    have he : (Atoms.ofInterp J).extent = J.holds := by
      funext k es
      refine propext ⟨?_, fun h => ?_⟩
      · rintro ⟨b, rfl, h⟩; simpa [Atoms.ofInterp] using h
      · obtain ⟨b, rfl, -⟩ := hup k es h; exact ⟨b, rfl, by simpa [Atoms.ofInterp] using h⟩
    refine ⟨⟨fun e h => ?_, fun k b h => ?_⟩, he ▸ hC⟩
    · simpa [Atoms.ofInterp] using hlo e.1 [e.2] ⟨_, rfl, h⟩
    · obtain ⟨b', hb, h⟩ := hup k [b] (by simpa [Atoms.ofInterp] using h)
      cases hb; exact h

theorem constrained_implications_nonempty_iff :
    (V.constrained (Implication.toClause '' K)).Nonempty ↔ Implication.Guard K V.lo V.up := by
  rw [constrained_eq, ← Implication.family_eq_clauses, Set.image_nonempty, Implication.guard_iff_nonempty]

theorem possibleAnsOver_iff_of_dualHorn (hCs : ∀ c ∈ Cs, c.Horn fun k => !pol k)
    (hne : (V.constrained Cs).Nonempty) (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (V.constrained Cs) I q a ↔ PossibleAnsA
      (.ofInterp (Clause.meet keyBase (fun k => !pol k) (Clause.family keyBase V.lo V.up Cs))) I q a := by
  rw [constrained_eq, Set.image_nonempty] at hne
  rw [constrained_eq, possibleAnsOver_iff_of_cofinal (Set.singleton_subset_iff.2 (Clause.meet_mem hCs hne))
    (fun J hJ => ⟨_, rfl, (Clause.meet_le hJ).flip fun _ => rfl⟩) hcons hq]
  simp [PossibleAnsOver, PossibleAnsA]

theorem possibleAnsOver_iff_of_upward (hK : Implication.Upward pol K) (hg : Implication.Guard K V.lo V.up)
    (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (V.constrained (Implication.toClause '' K)) I q a ↔
      PossibleAnsA (.ofInterp (Implication.upper keyBase V.lo V.up K pol)) I q a := by
  rw [Implication.upper_eq_meet hg, Implication.family_eq_clauses]
  refine possibleAnsOver_iff_of_dualHorn ?_ (constrained_implications_nonempty_iff.2 hg) hcons hq
  rintro _ ⟨i, hi, rfl⟩
  rw [Implication.horn_toClause_iff]
  have := hK i hi
  cases h1 : pol i.prem.1 <;> cases h2 : pol i.concl.1 <;> simp_all

end AtomInterval

end Cascade.Reference
