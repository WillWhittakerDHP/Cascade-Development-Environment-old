import Form.OpenGlue

/-!
# Recombination when only the inside's completion keeps to its side

`Form.Pres.Open.Cut.recomb_completes` glues the inside of one completion to the outside of another across a sealed cut
whose interface referents have no declared parts or wholes.  Neither restriction is needed.  It is enough that sides are
constant along containment above each holder, that leaf names determine sides, that the two interface values agree, and
that the completion supplying the inside has no connection between an inside leaf and an outside one
(`recomb_completes`).  The presentation may license such connections, and the other completion may have them.  The
premise on the first completion cannot be dropped (`Unsealed.no_recombination`), nor can constancy along containment,
even for a resolved presentation (`Form.Pres.Open.Straddle.nested_no_recombination`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.OneSidedSeal
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open

/-- The parts and recombination of a side assignment that need not be a sealed cut of the presentation at hand: it is one
of the presentation that declares nothing.  For a sealed cut `C`, those of `sides C.side` are those of `C`. -/
def sides (s : ℕ → Side) : Cut ⟨[], [], [], [], [], [], [], []⟩ where
  side := s
  ups_ins := by simp
  ups_out := by simp
  ups_face := by simp
  face_bottom := by simp
  sealed_ext := by simp [holders]
  sealed_out := by simp [holders]

theorem recomb_completes {R : Pres} {s nm : ℕ → Side} {G₁ G₂ : Comp}
    (hs : ∀ o ∈ R.holders, ∀ x ∈ R.ups o, s x = s o) (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂)
    (keeps : ∀ e ∈ G₁.E, ((sides s).cls G₁ e.1 = .ins → (sides s).cls G₁ e.2 ≠ .out) ∧
      ((sides s).cls G₁ e.2 = .ins → (sides s).cls G₁ e.1 ≠ .out))
    (h₁ : (sides s).Disc nm G₁) (h₂ : (sides s).Disc nm G₂) (hf : (sides s).faceOf G₁ = (sides s).faceOf G₂) :
    R.Completes ((sides s).recomb G₁ G₂) ∧ (sides s).ins ((sides s).recomb G₁ G₂) = (sides s).ins G₁ ∧
      (sides s).out ((sides s).recomb G₁ G₂) = (sides s).out G₂ := by
  set C := sides s
  set K := C.recomb G₁ G₂
  have k₁ : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → a ∈ K.leaves ∧ K.owner a = G₁.owner a := fun a ha hc => by
    cases h : C.cls G₁ a with
    | ins => exact ⟨C.mem_recomb_leaves.2 (.inl ⟨ha, h⟩), C.owner_recomb_ins ha h⟩
    | face =>
      have := C.owner_recomb_face hf h₁ h₂ ha h
      exact ⟨C.mem_recomb_leaves.2 (.inr ⟨this.2.1, by simp [this.2.2]⟩), this.1⟩
    | out => exact (hc h).elim
  have k₂ : ∀ a ∈ G₂.leaves, C.cls G₂ a ≠ .ins → a ∈ K.leaves ∧ K.owner a = G₂.owner a := fun a ha hc =>
    ⟨C.mem_recomb_leaves.2 (.inr ⟨ha, hc⟩), C.owner_recomb_out h₁ h₂ ha hc⟩
  have cls {G : Comp} {a : ℕ} (e : K.owner a = G.owner a) : C.cls K a = C.cls G a := by simp only [Cut.cls, e]
  have side {G : Comp} (hG : R.Completes G) {x a : ℕ} (ha : a ∈ G.leaves) (hd : R.den G x a) : C.cls G a = s x := by
    obtain ⟨o, ho, hx⟩ := hd
    exact (C.cls_some ho).trans (hs o (R.mem_holders.2 (hG.own a ha o ho).1) x hx).symm
  have e₁ : ∀ e ∈ G₁.E, C.InEdge G₁ e → C.cls G₁ e.1 ≠ .out ∧ C.cls G₁ e.2 ≠ .out := fun e he h => by
    rcases h with h | h
    · exact ⟨by simp [h], (keeps e he).1 h⟩
    · exact ⟨(keeps e he).2 h, by simp [h]⟩
  refine ⟨⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩, ?_, ?_⟩
  · rcases C.mem_recomb_E.1 he with ⟨he, hi⟩ | ⟨he, hi⟩
    · exact ⟨(k₁ _ (hG₁.edges e he).1 (e₁ e he hi).1).1, (k₁ _ (hG₁.edges e he).2 (e₁ e he hi).2).1⟩
    · exact ⟨(k₂ _ (hG₂.edges e he).1 (not_or.1 hi).1).1, (k₂ _ (hG₂.edges e he).2 (not_or.1 hi).2).1⟩
  · rcases C.mem_recomb_leaves.1 ha with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact hG₁.own a ha o ((k₁ a ha (by simp [hc])).2 ▸ ho)
    · exact hG₂.own a ha o ((k₂ a ha hc).2 ▸ ho)
  · by_cases h : s x = .ins
    · obtain ⟨a, ha, hd⟩ := hG₁.pres x hx hu
      have := k₁ a ha (by simp [side hG₁ ha hd, h])
      exact ⟨a, this.1, hd.imp fun o ho => ⟨this.2.trans ho.1, ho.2⟩⟩
    · obtain ⟨a, ha, hd⟩ := hG₂.pres x hx hu
      have := k₂ a ha (by simp [side hG₂ ha hd, h])
      exact ⟨a, this.1, hd.imp fun o ho => ⟨this.2.trans ho.1, ho.2⟩⟩
  · rcases C.mem_recomb_E.1 he with ⟨he, hi⟩ | ⟨he, hi⟩
    · rw [(k₁ _ (hG₁.edges e he).1 (e₁ e he hi).1).2, (k₁ _ (hG₁.edges e he).2 (e₁ e he hi).2).2]
      exact hG₁.lic e he
    · rw [(k₂ _ (hG₂.edges e he).1 (not_or.1 hi).1).2, (k₂ _ (hG₂.edges e he).2 (not_or.1 hi).2).2]
      exact hG₂.lic e he
  · by_cases h : s e.1 = .ins ∨ s e.2 = .ins
    · obtain ⟨f, hf, d₁, d₂⟩ := hG₁.kn e he
      have hl := hG₁.edges f hf
      have hi : C.InEdge G₁ f := by simpa only [Cut.InEdge, side hG₁ hl.1 d₁, side hG₁ hl.2 d₂] using h
      exact ⟨f, C.mem_recomb_E.2 (.inl ⟨hf, hi⟩),
        d₁.imp fun o ho => ⟨(k₁ _ hl.1 (e₁ f hf hi).1).2.trans ho.1, ho.2⟩,
        d₂.imp fun o ho => ⟨(k₁ _ hl.2 (e₁ f hf hi).2).2.trans ho.1, ho.2⟩⟩
    · obtain ⟨f, hf, d₁, d₂⟩ := hG₂.kn e he
      have hl := hG₂.edges f hf
      have hi : ¬ C.InEdge G₂ f := by simpa only [Cut.InEdge, side hG₂ hl.1 d₁, side hG₂ hl.2 d₂] using h
      exact ⟨f, C.mem_recomb_E.2 (.inr ⟨hf, hi⟩),
        d₁.imp fun o ho => ⟨(k₂ _ hl.1 (not_or.1 hi).1).2.trans ho.1, ho.2⟩,
        d₂.imp fun o ho => ⟨(k₂ _ hl.2 (not_or.1 hi).2).2.trans ho.1, ho.2⟩⟩
  · have hl : ∀ a, C.InLeaf K a ↔ C.InLeaf G₁ a := fun a => by
      refine ⟨fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ⟨(k₁ a ha hc).1, by rwa [cls (k₁ a ha hc).2]⟩⟩
      rcases C.mem_recomb_leaves.1 ha with ⟨ha, h⟩ | ⟨ha, h⟩
      · exact ⟨ha, by simp [h]⟩
      · rw [cls (k₂ a ha h).2] at hc
        cases e : C.cls G₂ a with
        | ins => exact (h e).elim
        | out => exact (hc e).elim
        | face =>
          have := C.owner_recomb_face hf.symm h₂ h₁ ha e
          exact ⟨this.2.1, by simp [this.2.2]⟩
    refine Cut.Part.ext' (Set.ext hl) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases h : C.InLeaf G₁ a
      · simp [Cut.ins, h, (hl a).2 h, (k₁ a h.1 h.2).2]
      · simp [Cut.ins, h, mt (hl a).1 h]
    · constructor
      · rintro ⟨he, hi⟩
        rcases C.mem_recomb_E.1 he with h | ⟨he, h⟩
        · exact h
        · have hl := hG₂.edges e he
          rw [Cut.InEdge, cls (k₂ _ hl.1 (not_or.1 h).1).2, cls (k₂ _ hl.2 (not_or.1 h).2).2] at hi
          exact (h hi).elim
      · rintro ⟨he, hi⟩
        have hl := hG₁.edges e he
        refine ⟨C.mem_recomb_E.2 (.inl ⟨he, hi⟩), ?_⟩
        rwa [Cut.InEdge, cls (k₁ _ hl.1 (e₁ e he hi).1).2, cls (k₁ _ hl.2 (e₁ e he hi).2).2]
  · have hl : ∀ a, C.OutLeaf K a ↔ C.OutLeaf G₂ a := fun a => by
      refine ⟨fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ⟨(k₂ a ha hc).1, by rwa [cls (k₂ a ha hc).2]⟩⟩
      rcases C.mem_recomb_leaves.1 ha with ⟨ha, h⟩ | h
      · exact (hc (C.cls_recomb_ins ha h)).elim
      · exact h
    refine Cut.Part.ext' (Set.ext hl) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases h : C.OutLeaf G₂ a
      · simp [Cut.out, h, (hl a).2 h, (k₂ a h.1 h.2).2]
      · simp [Cut.out, h, mt (hl a).1 h]
    · constructor
      · rintro ⟨he, hi⟩
        rcases C.mem_recomb_E.1 he with ⟨he, h⟩ | h
        · have hl := hG₁.edges e he
          exact (hi (h.imp (C.cls_recomb_ins hl.1) (C.cls_recomb_ins hl.2))).elim
        · exact h
      · rintro ⟨he, hi⟩
        have hl := hG₂.edges e he
        refine ⟨C.mem_recomb_E.2 (.inr ⟨he, hi⟩), ?_⟩
        rwa [Cut.InEdge, cls (k₂ _ hl.1 (not_or.1 hi).1).2, cls (k₂ _ hl.2 (not_or.1 hi).2).2]

end Cascade.Form.OpenGlue.OneSidedSeal
