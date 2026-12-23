import CascadeMemory.Organization.CellScope.ListingStability

/-!
# Locality at the descriptions a question reaches

`reach` lists the pairs (key, description) at which `fsemA` can consult its supplier: law calls are followed
with their evaluated arguments, and a quantifier ranges over every declared description.  Two suppliers
that agree at the bearers which the interpretations admissible under either refer to through reached pairs
give the same verdict (`semanticAnswerA_congr_reach`).  So a question whose reached pairs name class blobs, and only
descriptions with every candidate listed, is listing-stable (`ReachListed.listingStable`), whatever
the candidates of other descriptions.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- The pairs (key, description) at which `fsemA` reads the supplier, `n` descriptions being declared.  An
unbound variable evaluates to description `0`; reports read no structural atom and so reach nothing. -/
def reach (n : ℕ) : List Law → List ℕ → Fml → List (Key × ℕ)
  | L, env, .not p => reach n L env p
  | L, env, .and p q => reach n L env p ++ reach n L env q
  | L, env, .or p q => reach n L env p ++ reach n L env q
  | _, env, .constituent X t => [(.constituent X, t.eval env)]
  | _, env, .member X t => [(.member X, t.eval env)]
  | _, env, .inComponent X c t => [(.inComponent X c, t.eval env)]
  | _, env, .reaches t Y ℓ => [(.reaches Y ℓ, t.eval env)]
  | L, env, .law i args =>
      match _hL : L[i]? with
      | some lw => reach n (L.take i) (args.map (Tm.eval env)) lw.body
      | none => []
  | L, env, .allQ κ p => (List.range n).flatMap fun x => reach n L (x :: env) κ ++ reach n L (x :: env) p
  | L, env, .someQ κ p => (List.range n).flatMap fun x => reach n L (x :: env) κ ++ reach n L (x :: env) p
  | _, _, _ => []
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The pairs reached by the presupposition, the body and the constraints. -/
def reached (I : InputA) (q : Question) : List (Key × ℕ) :=
  reach I.nDesc I.laws [] q.presup ++ reach I.nDesc I.laws [] q.body ++
    I.constraints.flatMap (reach I.nDesc I.laws [])

/-- The suppliers agree at the bearers `W` refers to through the pairs of `R`. -/
def AgreeReached (A A' : Atoms) (W : World) (R : List (Key × ℕ)) : Prop :=
  ∀ p ∈ R, ∀ b, W.ref p.2 = some b → (A.holds p.1 b ↔ A'.holds p.1 b)

theorem fsemA_congr_reach {A A' : Atoms} {n : ℕ} {W : World} (L : List Law) (env : List ℕ) (φ : Fml)
    (h : AgreeReached A A' W (reach n L env φ)) : fsemA A n W L env φ ↔ fsemA A' n W L env φ := by
  unfold AgreeReached at h
  induction L, env, φ using reach.induct with
  | case1 _ _ _ ih => rw [reach] at h; rw [fsemA, fsemA, ih h]
  | case2 _ _ _ _ ih₁ ih₂ | case3 _ _ _ _ ih₁ ih₂ =>
    simp only [reach, List.mem_append, or_imp, forall_and] at h
    rw [fsemA, fsemA, ih₁ h.1, ih₂ h.2]
  | case8 _ _ i args lw hL ih =>
    simp only [List.map_subtype, List.unattach_attach] at ih
    rw [reach] at h; rw [fsemA, fsemA]
    grind
  | case9 _ _ i args hL => rw [fsemA, fsemA]; grind
  | case10 _ _ _ _ ih₁ ih₂ | case11 _ _ _ _ ih₁ ih₂ =>
    simp only [reach, List.mem_flatMap, List.mem_range, List.mem_append] at h
    have hκ x hx := ih₁ x fun p hp => h p ⟨x, hx, .inl hp⟩
    have hp x hx := ih₂ x fun p hp => h p ⟨x, hx, .inr hp⟩
    rw [fsemA, fsemA]
    grind
  | case4 | case5 | case6 | case7 =>
    simp only [reach, List.mem_singleton, forall_eq, Atoms.holds] at h
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right (h b)
  | case12 _ _ φ => cases φ <;> simp_all [fsemA]

theorem reach_keys (n : ℕ) (L : List Law) (env : List ℕ) (φ : Fml) :
    ∀ p ∈ reach n L env φ, p.1 ∈ ckeys L φ := by
  induction L, env, φ using reach.induct
  case case12 => simp_all [reach]
  all_goals
    rw [reach, ckeys]
    try simp_all only [List.map_subtype, List.unattach_attach]
    grind

/-- An interpretation at whose reached referents the suppliers agree is admissible under both or neither, with
the same answer. -/
theorem admissibleA_congr_reach {A A' : Atoms} {I : InputA} {q : Question} {W : World}
    (h : AgreeReached A A' W (reached I q)) (hW : AdmissibleA A I W) :
    AdmissibleA A' I W ∧ answerOfA A I q W = answerOfA A' I q W := by
  simp only [reached, AgreeReached, List.mem_append, List.mem_flatMap, or_imp, forall_and] at h
  refine ⟨⟨hW.dom, hW.exist, fun c hc => (fsemA_congr_reach _ _ _ fun p hp =>
    h.2 p ⟨c, hc, hp⟩).1 (hW.cons c hc), hW.rep⟩, ?_⟩
  unfold answerOfA
  rw [propext (fsemA_congr_reach _ _ _ h.1.1), propext (fsemA_congr_reach _ _ _ h.1.2)]

theorem semanticAnswerA_congr_reach {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ W, AdmissibleA A I W ∨ AdmissibleA A' I W → AgreeReached A A' W (reached I q)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp (a : Ans) : PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
    constructor
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨hW', he⟩ := admissibleA_congr_reach (h W (.inl hW)) hW
      exact ⟨W, hW', he.symm⟩
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨hW', he⟩ := admissibleA_congr_reach (fun p hp b hb => (h W (.inr hW) p hp b hb).symm) hW
      exact ⟨W, hW', he.symm⟩
  unfold semanticAnswerA possSemA
  congr 2 <;> exact decide_eq_decide.2 (hp _)

/-- The listing marker read at reached pairs only: each names a class blob, and a description all of whose
candidates are listed. -/
def ReachListed (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ p ∈ reached I.toA q, p.1.whole < S.classBlobBound ∧ ∀ o ∈ I.toA.candOf p.2, ∀ b ∈ o, b ∈ S.bs

instance (S : Spec) (I : Input) (q : Question) : Decidable (ReachListed S I q) := by
  unfold ReachListed; infer_instance

theorem ReachListed.listingStable {S : Spec} {I : Input} {q : Question} (h : ReachListed S I q) :
    ListingStable S I q := by
  intro S' hS
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine (semanticAnswerA_congr_reach fun W hW p hp b hb => ?_).symm
  have hd : W.ref p.2 ∈ I.toA.candOf p.2 := hW.elim (·.dom _) (·.dom _)
  exact hS.holds_agree (h p hp).1 ((h p hp).2 _ hd b hb)

theorem reachListed_of_cellScopeC {S : Spec} {I : Input} {q : Question} (h : cellScopeC S I q = .listed) :
    ReachListed S I q := by
  obtain ⟨hb, hk⟩ := cellScopeC_listed S h
  refine fun p hp => ⟨hk _ ?_, fun o ho b hbo => hb b ?_⟩
  · simp only [reached, relevantKeysC, List.mem_append, List.mem_flatMap] at hp ⊢
    exact hp.imp (.imp (reach_keys _ _ _ _ p) (reach_keys _ _ _ _ p))
      fun ⟨c, hc, h⟩ => ⟨c, hc, reach_keys _ _ _ _ p h⟩
  · obtain rfl : o = some b := hbo
    by_cases hd : p.2 < I.toA.nDesc
    · simp only [InputA.candBearers, List.mem_flatMap, List.mem_range, List.mem_filterMap, id_eq]
      exact ⟨p.2, hd, _, ho, rfl⟩
    · simp [InputA.candOf, hd] at ho

theorem Counterexamples.b_reachListed : ReachListed S Ib qGas ∧ cellScopeC S Ib qGas = .unlisted [13] :=
  ⟨by simp [ReachListed, reached, reach, qGas, Ib, Input.toA]; decide, b_markerC⟩

end Cascade.Organization.CellScope.Listing
