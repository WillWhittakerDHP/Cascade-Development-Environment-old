import CascadeMemory.Choice.Transversal.ExactConverses

/-!
# Disturbing tests redescribed so the hitting theorem applies

1. Compound tests. The joint observation `tJ : Set ι → X → P` is itself a test family indexed
   by choices. Sufficiency of `J` for the joint observation is `Sufficient I tJ {J} Γ` (singleton
   menu), so the ordinary hitting theorem applies with one compound test
   (`sufficient_compound_iff_compound_hits`). `MeetAt tJ J Γ` says exactly that the menus
   `{J}` and `singles J = {{i} | i ∈ J}` have the same joint cells on `Γ` (`meetAt_iff_cells_eq`), and exactly that
   they are equally sufficient for every downward-closed issue (`meetAt_iff_compound_replaceable`).  Menus of compound
   tests are not choices of original tests: for `ExactConverses.tEx` the menu `{{a}, {a, b}}` is sufficient and the
   choice `{a, b}` is not (`compoundMenu_not_original`).
2. Histories. States `S`, readings `r i : S → O`, effects `e i : S → S`. A history `(τ, i)`
   is the non-disturbing test `hist r e (τ, i) s = r i (run e τ s)`. Reading a sequence `σ` in order
   (`readSeq`) has the same cells as reading all histories of its nonempty prefixes (`prefSet σ`),
   so sequence sufficiency is an instance of `sufficient_iff_hits` over histories (`seqSufficient_iff_hits`), and is
   monotone under prefix extension (`seqSufficient_mono_prefix`). The `ExactConverses.tEx` example is the order
   `[b, a]`; the order `[a, b]` is sufficient (`order_lost`). Under non-disturbing effects, history tests depend only on
   the last test and every joint observation that reads exactly the chosen tests in some order satisfies `MeetAt`; for
   orders with `ord {i} = [i]`, `meetAt_ordered_iff` is the exact condition.
-/

namespace Cascade.Choice.Transversal.Redescription

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal ExactConverses

/-! ## 1. Compound tests -/

section Compound

variable {X ι P : Type}

/-- The menu of single tests of `J`, as compound tests: `{{i} | i ∈ J}`. -/
def singles (J : Set ι) : Set (Set ι) := (fun i => ({i} : Set ι)) '' J

/-! Disturbing sufficiency of `J` is ordinary sufficiency of the one compound test `J`:
it is written `Sufficient I tJ {J} Γ` throughout (its cells are `jointCell tJ {J} Γ x`). -/

theorem sufficient_compound_iff_compound_hits {I : Issue X} (hI : DownClosed I) (tJ : Set ι → X → P)
    (J : Set ι) (Γ : Set X) :
    Sufficient I tJ {J} Γ ↔ ∀ S ⊆ Γ, S.Nonempty → S ∉ I → Breaks tJ J S := by
  rw [sufficient_iff_hits hI]
  simp

theorem jointCell_singles (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) (x : X) :
    jointCell tJ (singles J) Γ x = jointCell (single tJ) J Γ x := by
  ext y
  simp [jointCell, singles, single]

theorem meetAt_iff_cells_eq (tJ : Set ι → X → P) (J : Set ι) (Γ : Set X) :
    MeetAt tJ J Γ ↔ ∀ x ∈ Γ, jointCell tJ {J} Γ x = jointCell tJ (singles J) Γ x := by
  constructor
  · intro h x hx
    rw [jointCell_singles]
    exact jointCell_compound_eq_single h hx
  · intro h x hx y hy
    have hc := h y hy
    rw [jointCell_singles] at hc
    constructor
    · intro hxy
      have : x ∈ jointCell tJ {J} Γ y := ⟨hx, by simpa using hxy⟩
      rw [hc] at this
      exact this.2
    · intro hall
      have : x ∈ jointCell (single tJ) J Γ y := ⟨hx, hall⟩
      rw [← hc] at this
      simpa using this.2

theorem sufficient_congr_cells {I : Issue X} {t : ι → X → P} {M N : Set ι} {Γ : Set X}
    (h : ∀ x ∈ Γ, jointCell t M Γ x = jointCell t N Γ x) :
    Sufficient I t M Γ ↔ Sufficient I t N Γ :=
  ⟨fun hs x hx => h x hx ▸ hs x hx, fun hs x hx => (h x hx).symm ▸ hs x hx⟩

theorem meetAt_iff_compound_replaceable {tJ : Set ι → X → P} {J : Set ι} {Γ : Set X} :
    MeetAt tJ J Γ ↔
      ∀ I : Issue X, DownClosed I → (Sufficient I tJ {J} Γ ↔ Sufficient I tJ (singles J) Γ) := by
  rw [meetAt_iff_forall_iff]
  refine forall_congr' fun I => forall_congr' fun hI => ?_
  rw [sufficient_iff_hits hI (t := tJ) (J := singles J)]
  simp only [HitsD, singles, Set.exists_mem_image]
  exact Iff.rfl

theorem compoundMenu_not_original :
    Sufficient (partIssue (id : Bool → Bool)) tEx {({false} : Set Bool), {false, true}} Set.univ ∧
    ¬ Sufficient (partIssue (id : Bool → Bool)) tEx {{false, true}} Set.univ := by
  refine ⟨?_, tEx_not_sufficient_ab⟩
  have hd : DownClosed (partIssue (id : Bool → Bool)) :=
    fun s u hus ⟨a, ha⟩ => ⟨a, fun w hw => ha w (hus hw)⟩
  exact sufficient_mono hd (Set.singleton_subset_iff.2 (Or.inl rfl))
    tEx_sufficient_a

end Compound

/-! ## 2. Histories -/

section Histories

variable {S ι O : Type}

/-- Apply the effects of a sequence of tests, first test first. -/
def run (e : ι → S → S) : List ι → S → S
  | [], s => s
  | i :: τ, s => run e τ (e i s)

/-- The history test `(τ, i)`: perform `τ` (only its effects matter), then read test `i`. -/
def hist (r : ι → S → O) (e : ι → S → S) : List ι × ι → S → O :=
  fun h s => r h.2 (run e h.1 s)

/-- Reading a sequence in order: the record of every reading, each after the earlier effects. -/
def readSeq (r : ι → S → O) (e : ι → S → S) : List ι → S → List O
  | [], _ => []
  | i :: σ, s => r i s :: readSeq r e σ (e i s)

/-- The histories of the nonempty prefixes of `σ`. -/
def prefSet : List ι → Set (List ι × ι)
  | [] => ∅
  | i :: σ => insert ([], i) ((fun h => (i :: h.1, h.2)) '' prefSet σ)

theorem mem_prefSet_iff (σ : List ι) (h : List ι × ι) : h ∈ prefSet σ ↔ h.1 ++ [h.2] <+: σ := by
  induction σ generalizing h with
  | nil => simp [prefSet]
  | cons i σ ih =>
    obtain ⟨τ, j⟩ := h
    simp only [prefSet, Set.mem_insert_iff, Set.mem_image, Prod.mk.injEq, List.prefix_cons_iff]
    cases τ with
    | nil =>
      simp only [List.nil_append, List.cons_ne_nil, false_or, List.cons.injEq, true_and]
      constructor
      · rintro (h | ⟨_, -, h1, -⟩)
        · exact ⟨[], ⟨h, rfl⟩, List.nil_prefix⟩
        · exact h1.elim
      · rintro ⟨t, ⟨h, -⟩, -⟩
        exact Or.inl h
    | cons k τ =>
      simp only [List.cons_append, List.cons_ne_nil, false_or, List.cons.injEq, false_and]
      constructor
      · rintro ⟨⟨τ', j'⟩, hm, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨τ' ++ [j'], ⟨rfl, rfl⟩, (ih _).1 hm⟩
      · rintro ⟨t, ⟨rfl, rfl⟩, ht⟩
        exact ⟨(τ, j), (ih _).2 ht, ⟨rfl, rfl⟩, rfl⟩

variable (r : ι → S → O) (e : ι → S → S)

theorem readSeq_eq_iff (σ : List ι) (x y : S) :
    readSeq r e σ x = readSeq r e σ y ↔ ∀ h ∈ prefSet σ, hist r e h x = hist r e h y := by
  induction σ generalizing x y with
  | nil => simp [readSeq, prefSet]
  | cons i σ ih =>
    simp only [readSeq, List.cons.injEq, ih, prefSet, Set.forall_mem_insert,
      Set.forall_mem_image]
    rfl

/-- The sequential cell of `x` in `Γ`: initial states whose in-order record matches `x`'s. -/
def seqCell (σ : List ι) (Γ : Set S) (x : S) : Set S :=
  {y | y ∈ Γ ∧ readSeq r e σ y = readSeq r e σ x}

/-- The sequence `σ`, performed in order, suffices for `I` on `Γ`. -/
def SeqSufficient (I : Issue S) (σ : List ι) (Γ : Set S) : Prop :=
  ∀ x ∈ Γ, seqCell r e σ Γ x ∈ I

theorem seqCell_eq_jointCell (σ : List ι) (Γ : Set S) (x : S) :
    seqCell r e σ Γ x = jointCell (hist r e) (prefSet σ) Γ x := by
  ext y
  simp only [seqCell, jointCell, Set.mem_setOf_eq, readSeq_eq_iff]

theorem seqSufficient_iff_sufficient {I : Issue S} (σ : List ι) (Γ : Set S) :
    SeqSufficient r e I σ Γ ↔ Sufficient I (hist r e) (prefSet σ) Γ := by
  simp only [SeqSufficient, Sufficient, seqCell_eq_jointCell]

theorem seqSufficient_iff_hits {I : Issue S} (hI : DownClosed I) (σ : List ι) (Γ : Set S) :
    SeqSufficient r e I σ Γ ↔
      ∀ T ⊆ Γ, T.Nonempty → T ∉ I → ∃ h, h.1 ++ [h.2] <+: σ ∧ Breaks (hist r e) h T := by
  rw [seqSufficient_iff_sufficient, sufficient_iff_hits hI]
  simp only [mem_prefSet_iff]

theorem prefSet_mono {σ σ' : List ι} (h : σ <+: σ') : prefSet σ ⊆ prefSet σ' := by
  intro p hp
  rw [mem_prefSet_iff] at hp ⊢
  exact hp.trans h

theorem seqSufficient_mono_prefix {I : Issue S} (hI : DownClosed I) {σ σ' : List ι} {Γ : Set S}
    (h : σ <+: σ') (hs : SeqSufficient r e I σ Γ) : SeqSufficient r e I σ' Γ := by
  rw [seqSufficient_iff_sufficient] at hs ⊢
  exact sufficient_mono hI (prefSet_mono h) hs

/-! ### Non-disturbing effects: history tests depend only on the last test -/

/-- Effects leave every reading unchanged. -/
def NonDisturbing : Prop := ∀ i j s, r j (e i s) = r j s

variable {r e}

theorem hist_of_nonDisturbing (hnd : NonDisturbing r e) (h : List ι × ι) (s : S) :
    hist r e h s = r h.2 s := by
  obtain ⟨τ, j⟩ := h
  induction τ generalizing s with
  | nil => rfl
  | cons i τ ih =>
    show r j (run e τ (e i s)) = r j s
    exact (ih (e i s)).trans (hnd i j s)

theorem readSeq_eq_iff_of_nonDisturbing (hnd : NonDisturbing r e) (σ : List ι) (x y : S) :
    readSeq r e σ x = readSeq r e σ y ↔ ∀ i ∈ σ, r i x = r i y := by
  rw [readSeq_eq_iff]
  simp only [hist_of_nonDisturbing hnd, mem_prefSet_iff]
  constructor
  · intro h i hi
    obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.1 hi
    exact h (l₁, i) ⟨l₂, by simp [hl]⟩
  · rintro h ⟨τ, j⟩ ⟨u, hu⟩
    exact h j (by rw [← hu]; simp)

theorem seqSufficient_iff_of_nonDisturbing {I : Issue S} (hnd : NonDisturbing r e) (σ : List ι)
    (Γ : Set S) : SeqSufficient r e I σ Γ ↔ Sufficient I r {i | i ∈ σ} Γ := by
  have hc : ∀ x, seqCell r e σ Γ x = jointCell r {i | i ∈ σ} Γ x := fun x => by
    ext y
    simp only [seqCell, jointCell, Set.mem_setOf_eq, readSeq_eq_iff_of_nonDisturbing hnd]
  simp only [SeqSufficient, Sufficient, hc]

/-! ### Ordered joint observations and the meet condition -/

variable (r e)

/-- A disturbing joint observation obtained by fixing an order `ord J` for each choice `J`. -/
def ordered (ord : Set ι → List ι) : Set ι → S → List O := fun J => readSeq r e (ord J)

variable {r e}

theorem meetAt_ordered_of_nonDisturbing (hnd : NonDisturbing r e) (ord : Set ι → List ι)
    (hord : ∀ J i, i ∈ ord J ↔ i ∈ J) (J : Set ι) (Γ : Set S) : MeetAt (ordered r e ord) J Γ := by
  intro x _ y _
  simp only [ordered, readSeq_eq_iff_of_nonDisturbing hnd, hord, Set.mem_singleton_iff,
    forall_eq]

/-- The first-position histories `([], i)`, `i ∈ J`: the single tests read on the initial state. -/
def firstSet (J : Set ι) : Set (List ι × ι) := (fun i => (([] : List ι), i)) '' J

theorem meetAt_ordered_iff (ord : Set ι → List ι) (hs : ∀ i, ord {i} = [i]) (J : Set ι)
    (Γ : Set S) :
    MeetAt (ordered r e ord) J Γ ↔
      ∀ x ∈ Γ, jointCell (hist r e) (prefSet (ord J)) Γ x = jointCell (hist r e) (firstSet J) Γ x := by
  have hsing : ∀ i (x y : S), ordered r e ord {i} x = ordered r e ord {i} y ↔ r i x = r i y := by
    intro i x y
    simp [ordered, hs, readSeq]
  have hfirst : ∀ x y : S, (∀ i ∈ J, r i x = r i y) ↔
      ∀ h ∈ firstSet J, hist r e h x = hist r e h y := by
    intro x y
    simp [firstSet, hist, run]
  constructor
  · intro h x hx
    ext y
    simp only [jointCell, Set.mem_setOf_eq]
    refine and_congr_right fun hy => ?_
    rw [← readSeq_eq_iff, ← hfirst]
    have := h y hy x hx
    simp only [hsing] at this
    exact this
  · intro h x hx y hy
    have hc := h y hy
    simp only [hsing]
    have e1 : x ∈ jointCell (hist r e) (prefSet (ord J)) Γ y ↔
        x ∈ jointCell (hist r e) (firstSet J) Γ y := by rw [hc]
    simp only [jointCell, Set.mem_setOf_eq, hx, true_and] at e1
    rw [ordered, readSeq_eq_iff, e1, hfirst]

/-! ### The `ExactConverses.tEx` example as two orders -/

/-- Two tests on `S = Bool`: `a = false` reads the state and leaves it; `b = true` reads `false`
and resets the state to `false`. -/
def rEx : Bool → Bool → Bool := fun i s => if i then false else s
def eEx : Bool → Bool → Bool := fun i s => if i then false else s

theorem ex_ab_sufficient :
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false, true] Set.univ := by
  intro x _
  refine ⟨x, fun w hw => ?_⟩
  have h : readSeq rEx eEx [false, true] w = readSeq rEx eEx [false, true] x := hw.2
  simpa [readSeq, rEx, eEx] using h

theorem ex_ba_not_sufficient :
    ¬ SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [true, false] Set.univ := by
  intro h
  obtain ⟨a, ha⟩ := h false trivial
  have h1 : id true = a := ha true ⟨trivial, by simp [readSeq, rEx, eEx]⟩
  have h2 : id false = a := ha false ⟨trivial, rfl⟩
  exact absurd (h1.trans h2.symm) (by decide)

theorem ex_a_sufficient :
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false] Set.univ := by
  intro x _
  refine ⟨x, fun w hw => ?_⟩
  have h : readSeq rEx eEx [false] w = readSeq rEx eEx [false] x := hw.2
  simpa [readSeq, rEx, eEx] using h

theorem tEx_cells_eq_ba (x y : Bool) :
    (tEx {false} x = tEx {false} y ↔ readSeq rEx eEx [false] x = readSeq rEx eEx [false] y) ∧
    (tEx {false, true} x = tEx {false, true} y ↔
      readSeq rEx eEx [true, false] x = readSeq rEx eEx [true, false] y) := by
  simp [tEx_false, tEx_both, readSeq, rEx, eEx]

theorem order_lost :
    {i | i ∈ [false, true]} = ({false, true} : Set Bool) ∧
    {i | i ∈ [true, false]} = ({false, true} : Set Bool) ∧
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false] Set.univ ∧
    SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [false, true] Set.univ ∧
    ¬ SeqSufficient rEx eEx (partIssue (id : Bool → Bool)) [true, false] Set.univ ∧
    ¬ ([false] <+: [true, false]) := by
  refine ⟨?_, ?_, ex_a_sufficient, ex_ab_sufficient, ex_ba_not_sufficient, ?_⟩
  · ext i; simp
  · ext i; simp [or_comm]
  · simp

theorem ex_disturbing : ¬ NonDisturbing rEx eEx := by
  intro h
  have := h true false true
  simp [rEx, eEx] at this

end Histories

end Cascade.Choice.Transversal.Redescription
