import Cascade.Language.Horn
import Mathlib.Data.Finset.Card

/-!
# The deciding member of finitely many Horn clauses, by propagation

For finitely many clauses Horn along `pol` over an interval, `Clause.propagate` starts at the least member of
the interval along `pol` and, in each round, makes true the rising literals of the violated clauses.  After as
many rounds as there are clauses, each round examining every clause once, the result is a member of the clause
family iff the family is nonempty (`Clause.nonempty_iff_propagate_mem`), and is then the pointwise meet at which
necessity is decided (`Clause.propagate_eq_meet`).  For dual Horn clauses take the opposite orientation: the
result is the greatest member along `pol`, at which possibility is decided.
-/

set_option autoImplicit false

namespace Cascade.Language.Clause

variable {σ : Signature} {E : Type} [DecidableEq σ.rel] [DecidableEq E]

/-- One round: a tuple takes the value `pol` gives its symbol when some violated clause has the rising literal
on that tuple; the other tuples keep their value. -/
def raise (pol : σ.rel → Bool) (Cs : List (Clause σ E)) (X : σ.rel → List E → Bool) : σ.rel → List E → Bool :=
  fun r es => if Cs.any fun c => c.all (fun l => X l.atom.1 l.atom.2 != l.sign) &&
      c.any (fun l => l.sign == pol r && l.atom == (r, es)) then pol r else X r es

/-- The extent after as many rounds as there are clauses, from the least extent of the interval along `pol`. -/
def propagate (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) (Cs : List (Clause σ E)) :
    σ.rel → List E → Bool :=
  (raise pol Cs)^[Cs.length] fun r es => if pol r then lo r es else up r es

variable {pol : σ.rel → Bool} {Cs : List (Clause σ E)} {X : σ.rel → List E → Bool}

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem literal_holds_iff {l : Literal σ E} :
    l.Holds (fun r es => X r es = true) ↔ X l.atom.1 l.atom.2 = l.sign := by
  rcases l with ⟨_ | _, a⟩ <;> simp [Literal.Holds]

open Classical in
theorem raise_eq (r : σ.rel) (es : List E) : raise pol Cs X r es =
    if ∃ c ∈ Cs, ¬ c.Holds (fun r es => X r es = true) ∧ ⟨pol r, (r, es)⟩ ∈ c then pol r else X r es := by
  unfold raise
  congr 1
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, Holds,
    literal_holds_iff, not_exists, not_and, eq_iff_iff]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨_, _⟩, hl, h1, h2⟩ => by cases h1; cases h2; exact hl, fun h => ⟨_, h, rfl, rfl⟩⟩

theorem rises_holds_raise {l : Literal σ E} (hl : l.Rises pol)
    (h : l.Holds (fun r es => X r es = true) ∨
      ∃ c ∈ Cs, ¬ c.Holds (fun r es => X r es = true) ∧ l ∈ c) :
    l.Holds (fun r es => raise pol Cs X r es = true) := by
  rcases l with ⟨s, r, es⟩
  obtain rfl : s = pol r := hl
  rw [literal_holds_iff] at h ⊢
  rw [raise_eq]
  split_ifs with h'
  · rfl
  · exact h.resolve_right h'

variable {base : Interp σ E} {lo up : σ.rel → List E → Bool}

/-- The interpretation over `base` with a decidable extent. -/
abbrev ofBool (base : Interp σ E) (X : σ.rel → List E → Bool) : Interp σ E :=
  { base with holds := fun r es => X r es = true }

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem falls_holds {J : Interp σ E} (h : PolLE pol (ofBool base X) J) {l : Literal σ E} (hl : ¬ l.Rises pol)
    (hJ : l.Holds J.holds) : l.Holds (fun r es => X r es = true) := by
  rcases l with ⟨s, r, es⟩
  cases s <;> cases hp : pol r <;> simp only [Literal.Rises, Literal.Holds, hp, not_true_eq_false] at hl hJ ⊢
  · exact fun h1 => hJ (h.up r hp es h1)
  · exact h.down r hp es hJ

theorem raise_le {J : Interp σ E} (hJ : ∀ c ∈ Cs, c.Holds J.holds) (hH : ∀ c ∈ Cs, c.Horn pol)
    (h : PolLE pol (ofBool base X) J) : PolLE pol (ofBool base (raise pol Cs X)) J := by
  have key (r es) (hr : raise pol Cs X r es ≠ X r es) :
      raise pol Cs X r es = pol r ∧ (⟨pol r, (r, es)⟩ : Literal σ E).Holds J.holds := by
    rw [raise_eq] at hr ⊢
    split_ifs at hr ⊢ with h'
    · obtain ⟨c, hc, hno, hl⟩ := h'
      obtain ⟨l, hlc, hlJ⟩ := hJ c hc
      have hrl : l.Rises pol := by_contra fun hrl => hno ⟨l, hlc, falls_holds h hrl hlJ⟩
      exact ⟨rfl, hH c hc l hlc _ hl hrl rfl ▸ hlJ⟩
    · exact (hr rfl).elim
  refine ⟨h.dom, h.const, fun r hr es h1 => ?_, fun r hr es h1 => ?_⟩ <;>
    by_cases he : raise pol Cs X r es = X r es
  · exact h.up r hr es (he.symm.trans h1)
  · simpa [Literal.Holds, hr] using (key r es he).2
  · exact he.trans (h.down r hr es h1)
  · exact absurd h1 (by simpa [Literal.Holds, hr] using (key r es he).2)

variable (hH : ∀ c ∈ Cs, c.Horn pol)
include hH

theorem iterate_raise_le {J : Interp σ E}
    (hJ : J ∈ family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}) (n : ℕ) :
    PolLE pol (ofBool base ((raise pol Cs)^[n] fun r es => if pol r then lo r es else up r es)) J := by
  induction n with
  | zero => exact ⟨hJ.1.1.symm, hJ.1.2.1.symm, fun r hr es h => hJ.1.2.2.1 r es (by simpa [hr] using h),
      fun r hr es h => by simpa [hr] using hJ.1.2.2.2 r es h⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact raise_le hJ.2 hH ih

theorem nonempty_iff_propagate_mem :
    (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}).Nonempty ↔
      ofBool base (propagate lo up pol Cs) ∈
        family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs} := by
  classical
  refine ⟨fun ⟨J, hJ⟩ => ?_, fun h => ⟨_, h⟩⟩
  have hle := iterate_raise_le hH hJ
  unfold propagate
  set Y := fun n => (raise pol Cs)^[n] fun r es => if pol r then lo r es else up r es with hY
  have hs n : Y (n + 1) = raise pol Cs (Y n) := Function.iterate_succ_apply' _ _ _
  -- the clauses that have fired: one of their rising literals holds
  let W n := Cs.toFinset.filter fun c => ∃ l ∈ c, l.Rises pol ∧ l.Holds fun r es => Y n r es = true
  have hcount n : (∀ c ∈ Cs, c.Holds fun r es => Y n r es = true) ∨ n ≤ (W n).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases hall : ∀ c ∈ Cs, c.Holds fun r es => Y n r es = true
      · have : Y (n + 1) = Y n := by
          rw [hs]; funext r es; rw [raise_eq, if_neg]; exact fun ⟨c, hc, hno, _⟩ => hno (hall c hc)
        exact .inl (this ▸ hall)
      · refine .inr ((ih.resolve_left hall).trans_lt (Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩))
        · obtain ⟨hc, l, hl, hr, h⟩ := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨hc, l, hl, hr, hs n ▸ rises_holds_raise hr (.inl h)⟩
        · push Not at hall
          obtain ⟨c, hc, hno⟩ := hall
          obtain ⟨l, hl, hlJ⟩ := hJ.2 c hc
          have hr : l.Rises pol := by_contra fun hr => hno ⟨l, hl, falls_holds (hle n) hr hlJ⟩
          obtain ⟨-, l', hl', -, h⟩ := Finset.mem_filter.1 (hsub (Finset.mem_filter.2
            ⟨List.mem_toFinset.2 hc, l, hl, hr, hs n ▸ rises_holds_raise hr (.inr ⟨c, hc, hno, hl⟩)⟩))
          exact hno ⟨l', hl', h⟩
  have hin n r es : (pol r = true → lo r es = true → Y n r es = true) ∧
      (pol r = false → Y n r es = true → up r es = true) := by
    induction n with
    | zero => constructor <;> intro h <;> simp [hY, h]
    | succ n ih => rw [hs, raise_eq]; split_ifs <;> simp_all
  refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, fun c hc => ?_⟩
  · cases hr : pol r
    · exact (hle _).down r hr es (hJ.1.2.2.1 r es h)
    · exact (hin _ r es).1 hr h
  · cases hr : pol r
    · exact (hin _ r es).2 hr h
    · exact hJ.1.2.2.2 r es ((hle _).up r hr es h)
  · refine (hcount Cs.length).elim (· c hc) fun h => ?_
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ((List.toFinset_card_le Cs).trans h)
    obtain ⟨-, l, hl, -, h⟩ := Finset.mem_filter.1 (this ▸ List.mem_toFinset.2 hc)
    exact ⟨l, hl, h⟩

theorem propagate_eq_meet
    (hne : (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}).Nonempty) :
    ofBool base (propagate lo up pol Cs) =
      meet base pol (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}) := by
  have h1 := meet_le (pol := pol) ((nonempty_iff_propagate_mem hH).1 hne)
  have h2 := iterate_raise_le hH (meet_mem hH hne) Cs.length
  refine congrArg (Interp.mk _ _) (funext₂ fun r es => propext ?_)
  cases hr : pol r
  · simpa only [meet, hr, propagate] using Iff.intro (h1.down r hr es) (h2.down r hr es)
  · simpa only [meet, hr, propagate] using Iff.intro (h2.up r hr es) (h1.up r hr es)

end Cascade.Language.Clause
