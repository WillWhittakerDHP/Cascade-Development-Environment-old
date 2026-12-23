import Cascade.Invariance
import CascadeMemory.Reference.Identity.BearerAccounts

/-!
# What a redirection of referents leaves unchanged

`merge f W` redirects every referent through a map `f` that keeps existence, attribute values and structural facts of
every bearer.  Formulas without `refIs` and `coref` keep their truth values, also when they call laws whose bodies are
such formulas (`merge_iff`).  Admissibility is kept if moreover the redirected referents are among the candidates
and the constraints lie in the fragment (`merge_admissible`); a referent sent outside its candidate list is not
admitted (`merge_not_admissible`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerAccounts

open Cascade Cascade.Reference
open Cascade.Reference.Supplier (noAtoms)

/-- Every subformula of `φ` that names a bearer or compares two referents satisfies `P`.  A call to a law is let
through: its body is to be examined on its own. -/
def TokenAtoms (P : Fml → Prop) : Fml → Prop
  | .not p => TokenAtoms P p
  | .and p q | .or p q | .allQ p q | .someQ p q => TokenAtoms P p ∧ TokenAtoms P q
  | .exists_ b => P (.exists_ b)
  | .refIs t b => P (.refIs t b)
  | .coref t u => P (.coref t u)
  | _ => True

/-- What a formula can tell of a bearer without naming it or comparing it with another. -/
def profile (A : Atoms) (W : World) (b : ℕ) :
    (ℕ → Bool) × (ℕ → Prop) × (ℕ → Prop) × (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop) :=
  (fun a => W.val a b, fun X => A.constituent X b, fun X => A.member X b, fun X c => A.inComponent X c b,
    fun Y l => A.reaches b Y l)

section Congr

variable {A A' : Atoms} {W W' : World} {n : ℕ} {P : Fml → Prop}

/-- Interpretations whose descriptions have referents of the same profiles agree on every formula whose tests of
bearers themselves they agree on. -/
theorem fsemA_congr (hprof : ∀ d, (W'.ref d).map (profile A' W') = (W.ref d).map (profile A W))
    (hex : ∀ b, P (.exists_ b) → W'.ex b = W.ex b)
    (href : ∀ t b, P (.refIs t b) → ∀ d, W'.ref d = some b ↔ W.ref d = some b)
    (hco : ∀ t u, P (.coref t u) → ∀ d e, corefA W' d e ↔ corefA W d e) :
    ∀ (L : List Law) (env : List ℕ) (φ : Fml), (∀ lw ∈ L, TokenAtoms P lw.body) → TokenAtoms P φ →
      (fsemA A' n W' L env φ ↔ fsemA A n W L env φ)
  | L, env, .tt, _, _ | L, env, .ff, _, _ => by rw [fsemA, fsemA]
  | L, env, .not p, hL, h => by rw [fsemA, fsemA, fsemA_congr hprof hex href hco L env p hL h]
  | L, env, .and p q, hL, h | L, env, .or p q, hL, h => by
    rw [fsemA, fsemA, fsemA_congr hprof hex href hco L env p hL h.1, fsemA_congr hprof hex href hco L env q hL h.2]
  | L, env, .denotes t, _, _ => by
    rw [fsemA, fsemA]; have := congrArg Option.isSome (hprof (t.eval env)); simp at this
    simp [Option.ne_none_iff_isSome, this]
  | L, env, .exists_ b, _, h => by rw [fsemA, fsemA, hex b h]
  | L, env, .refIs t b, _, h => by rw [fsemA, fsemA, href t b h]
  | L, env, .coref t u, _, h => by rw [fsemA_coref_iff, fsemA_coref_iff, hco t u h]
  | L, env, .attrIs a t v, _, _ => by rw [fsemA, fsemA]; exact read _ fun c => c.1 a = v
  | L, env, .constituent X t, _, _ => by rw [fsemA, fsemA]; exact read _ fun c => c.2.1 X
  | L, env, .member X t, _, _ => by rw [fsemA, fsemA]; exact read _ fun c => c.2.2.1 X
  | L, env, .inComponent X c t, _, _ => by rw [fsemA, fsemA]; exact read _ fun p => p.2.2.2.1 X c
  | L, env, .reaches t Y l, _, _ => by rw [fsemA, fsemA]; exact read _ fun c => c.2.2.2.2 Y l
  | L, env, .law i args, hL, _ => by
    rw [fsemA, fsemA]
    split
    · rename_i lw h
      have := (List.getElem?_eq_some_iff.mp h).1
      exact fsemA_congr hprof hex href hco (L.take i) _ lw.body (fun l hl => hL l (List.mem_of_mem_take hl))
        (hL lw (List.mem_of_getElem? h))
    · exact Iff.rfl
  | L, env, .allQ κ p, hL, h => by
    rw [fsemA, fsemA]
    exact forall₂_congr fun x _ => imp_congr (fsemA_congr hprof hex href hco L _ κ hL h.1)
      (fsemA_congr hprof hex href hco L _ p hL h.2)
  | L, env, .someQ κ p, hL, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr (fsemA_congr hprof hex href hco L _ κ hL h.1)
      (fsemA_congr hprof hex href hco L _ p hL h.2)
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)
where
  read (d : ℕ) (Q : _ → Prop) : (∃ b, W'.ref d = some b ∧ Q (profile A' W' b)) ↔
      ∃ b, W.ref d = some b ∧ Q (profile A W b) := by
    have := congrArg (fun o => ∃ c, o = some c ∧ Q c) (hprof d)
    simpa [Option.map_eq_some_iff] using this

end Congr

/-- The fragment: bearers may be tested for existence, not named as referents nor compared. -/
def NoRefEq : Fml → Prop
  | .refIs _ _ | .coref _ _ => False
  | _ => True

variable {A : Atoms} {W : World} {f : ℕ → ℕ}

theorem profile_merge (hf : ProfilePreserving A W f) (d : ℕ) :
    ((merge f W).ref d).map (profile A (merge f W)) = (W.ref d).map (profile A W) := by
  have : profile A (merge f W) ∘ f = profile A W := funext fun b => by
    simp [profile, merge, hf.val, hf.constituent, hf.member, hf.inComponent, hf.reaches]
  rw [merge, Option.map_map]; exact congrArg (Option.map · _) this

/-- `merge_invariant` with law calls. -/
theorem merge_iff (hf : ProfilePreserving A W f) (n : ℕ) {L : List Law} (hL : ∀ lw ∈ L, TokenAtoms NoRefEq lw.body)
    (env : List ℕ) {φ : Fml} (hφ : TokenAtoms NoRefEq φ) :
    fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ :=
  fsemA_congr (profile_merge hf) (fun _ _ => rfl) (fun _ _ h => h.elim) (fun _ _ h => h.elim) L env φ hL hφ

/-! ## Admissibility -/

theorem merge_admissible {I : InputA} (hf : ProfilePreserving A W f) (hdom : ∀ d, (W.ref d).map f ∈ I.candOf d)
    (hL : ∀ lw ∈ I.laws, TokenAtoms NoRefEq lw.body) (hc : ∀ c ∈ I.constraints, TokenAtoms NoRefEq c)
    (h : AdmissibleA A I W) : AdmissibleA A I (merge f W) where
  dom := hdom
  exist d b hd hb := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (hf.ex c).trans (h.exist d c hd hc)
  cons c hcI := (merge_iff hf _ hL _ (hc c hcI)).2 (h.cons c hcI)
  rep r hr := by
    have := h.rep r hr
    cases hp : I.policyOf r.source <;> rw [hp] at this <;> simp_all [reportHolds, merge, hf.val]

/-- Bearers 0 and 1 have one profile, only bearer 1 is a candidate, and 1 is redirected to 0. -/
theorem merge_not_admissible :
    let I : InputA := ⟨1, [[some 1]], [], [], [], []⟩
    let W : World := ⟨fun d => if d = 0 then some 1 else none, fun _ => true, fun _ _ => false⟩
    ProfilePreserving noAtoms W toFirst ∧ AdmissibleA noAtoms I W ∧ ¬ AdmissibleA noAtoms I (merge toFirst W) := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩,
    ⟨fun d => ?_, fun _ _ _ _ => rfl, by simp, by simp⟩, fun h => ?_⟩
  · by_cases h : d = 0 <;> simp [InputA.candOf, h]
  · have := h.dom 0
    simp [InputA.candOf, merge, toFirst] at this

/-- Agreement on the fragment does not give a bearer renaming: `merge_iff` applies to this redirection
(`twin_profiles`). -/
theorem merge_not_biso : ¬ BIso (twin 1) (merge toFirst (twin 1)) := by
  rintro ⟨σ, hσ, href, -⟩
  have h0 := href 0
  have h1 := href 1
  simp only [merge, twin] at h0 h1
  simp at h0 h1
  exact absurd (hσ (h0.symm.trans h1)) (by decide)

end Cascade.Reference.Identity.BearerAccounts
