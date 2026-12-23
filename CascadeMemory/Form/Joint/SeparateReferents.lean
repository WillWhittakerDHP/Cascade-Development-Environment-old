import Cascade.Assembly
import Form.Joint

/-!
# When a report on one description leaves the others alone

Split the descriptions of a joint input into a set `D` and the rest.  Suppose that
no referent is a candidate on both sides; that the candidates of `D` exist in every completion; that each
report concerns one side only, and a report on `D` claims no link; and that each supplied constraint, and the type content as a
whole, is a matter of one side only.  Then any two admissible situations mix into an admissible one, which has the
references, attributes and types of the one on `D` and is otherwise the other (`jAdm_mix`).  So evidence about `D`, if
it leaves some situation, does not change the answers of a question about the rest (`field_unchanged`).  Attribute
conditions are of this kind (`attrIs_mix`).

The hypotheses are sufficient.  Without the respective one, the same report on one description settles a question it
left open: a shared candidate, a constraint, type content (`Examples.verdicts`), a referent that need not exist
(`Examples.verdicts_exists`).  In the leaking-pipe input the report is a link and a candidate is shared
(`Form.JointDemo.reach_determined_no`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Cascade.Form.Joint.SeparateReferents

open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput Cascade.Answer Cascade.Family

variable {J : JInput} {D : Set ℕ}

open Classical in
/-- The situation `s`, with the descriptions in `D` referring as in `s'` and their candidate referents having the
attributes and types they have in `s'`.  The completion is that of `s`. -/
noncomputable def mix (J : JInput) (D : Set ℕ) (s s' : JSit) : JSit where
  ref d := if d ∈ D then s'.ref d else s.ref d
  G := s.G
  v := { s.v with
    attr := fun a b => if ∃ d ∈ D, some b ∈ J.candOf d then s'.v.attr a b else s.v.attr a b
    mem := fun b t => if ∃ d ∈ D, some b ∈ J.candOf d then s'.v.mem b t else s.v.mem b t }

/-- On admissible situations, whether `φ` holds is a matter of the descriptions in `D` and their candidates alone, or of
the rest alone. -/
def OneSided (J : JInput) (D : Set ℕ) (φ : JSit → Prop) : Prop :=
  (∀ s s', J.JAdm s → J.JAdm s' → (φ (mix J D s s') ↔ φ s)) ∨ ∀ s s', J.JAdm s → J.JAdm s' → (φ (mix J D s s') ↔ φ s')

theorem jAdm_mix (href : ∀ d ∉ D, ∀ e ∈ D, ∀ x, some x ∈ J.candOf d → some x ∉ J.candOf e)
    (hex : ∀ G, J.pres.Completes G → ∀ d ∈ D, ∀ x, some x ∈ J.candOf d → J.pres.Exists G x)
    (hrep : ∀ r ∈ J.reports, (∀ d ∈ Claim.descs r.claim, d ∉ D) ∨
      (∀ d ∈ Claim.descs r.claim, d ∈ D) ∧ ∀ d e p, r.claim ≠ .link d e p)
    (hcons : ∀ c ∈ J.constraints, OneSided J D (J.jholds · c)) (htyp : OneSided J D J.typingOK)
    {s s' : JSit} (hs : J.JAdm s) (hs' : J.JAdm s') : J.JAdm (mix J D s s') := by
  have carry {φ : JSit → Prop} (h : OneSided J D φ) (h₁ : φ s) (h₂ : φ s') : φ (mix J D s s') :=
    h.elim (fun h => (h s s' hs hs').2 h₁) fun h => (h s s' hs hs').2 h₂
  have hin {d x} (hd : d ∈ D) (hx : s'.ref d = some x) : ∃ e ∈ D, some x ∈ J.candOf e := ⟨d, hd, hx ▸ hs'.dom d⟩
  have hout {d x} (hd : d ∉ D) (hx : s.ref d = some x) : ¬ ∃ e ∈ D, some x ∈ J.candOf e :=
    fun ⟨e, he, h⟩ => href d hd e he x (hx ▸ hs.dom d) h
  refine ⟨fun d => ?_, fun d x hx => ?_, hs.comp, fun r hr => ?_, fun c hc => carry (hcons c hc) (hs.cons c hc)
    (hs'.cons c hc), carry htyp hs.typ hs'.typ⟩
  · by_cases hd : d ∈ D
    · simpa [mix, hd] using hs'.dom d
    · simpa [mix, hd] using hs.dom d
  · by_cases hd : d ∈ D
    · obtain hx : s'.ref d = some x := by simpa [mix, hd] using hx
      exact hex _ hs.comp d hd x (hx ▸ hs'.dom d)
    · exact hs.exist d x (by simpa [mix, hd] using hx)
  · have h := hs.rep r hr
    have h' := hs'.rep r hr
    have den (h : claimDen s r.claim) (h' : claimDen s' r.claim) : claimDen (mix J D s s') r.claim := fun d hd => by
      by_cases hD : d ∈ D
      · simpa [mix, hD] using h' d hd
      · simpa [mix, hD] using h d hd
    have body (h : J.claimBody s r.claim) (h' : J.claimBody s' r.claim) : J.claimBody (mix J D s s') r.claim := by
      rcases hrep r hr with hd | ⟨hd, hl⟩
      · cases hc : r.claim <;> simp only [hc, Claim.descs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hd h ⊢
        case attr d a val =>
          intro b hb
          have hb : s.ref d = some b := by simpa [mix, hd] using hb
          simpa only [mix, if_neg (hout hd hb)] using h b hb
        case cls d t val =>
          intro b hb
          have hb : s.ref d = some b := by simpa [mix, hd] using hb
          simpa only [mix, if_neg (hout hd hb)] using h b hb
        all_goals simpa [claimBody, mix, hd] using h
      · cases hc : r.claim <;> simp only [hc, Claim.descs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hd h' ⊢
        case attr d a val =>
          intro b hb
          have hb : s'.ref d = some b := by simpa [mix, hd] using hb
          simpa only [mix, if_pos (hin hd hb)] using h' b hb
        case cls d t val =>
          intro b hb
          have hb : s'.ref d = some b := by simpa [mix, hd] using hb
          simpa only [mix, if_pos (hin hd hb)] using h' b hb
        case link d e p => exact (hl d e p hc).elim
        case ident => simpa [claimBody, mix, hd] using h'
    unfold reportOK at h h' ⊢
    split at h
    · exact ⟨den h.1 (by simp_all), body h.2 (by simp_all)⟩
    · exact body h (by simp_all)
    all_goals trivial

open Classical in
theorem attrIs_mix (href : ∀ d ∉ D, ∀ e ∈ D, ∀ x, some x ∈ J.candOf d → some x ∉ J.candOf e) {s s' : JSit}
    (hs : J.JAdm s) (hs' : J.JAdm s') (a d : ℕ) (val : Bool) :
    J.jholds (mix J D s s') (.attrIs a d val) ↔ J.jholds (if d ∈ D then s' else s) (.attrIs a d val) := by
  by_cases hd : d ∈ D
  · simp only [jholds, jholdsS, mix, hd, if_true]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [if_pos ⟨d, hd, hb ▸ hs'.dom d⟩]
  · simp only [jholds, jholdsS, mix, hd, if_false]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [if_neg fun ⟨e, he, h⟩ => href d hd e he b (hb ▸ hs.dom d) h]

/-- **No report on one side bears on the other.** -/
theorem field_unchanged {A : Type} (h : ∀ s s', J.JAdm s → J.JAdm s' → J.JAdm (mix J D s s')) {o : JSit → Prop}
    {q : JSit → A} (ho : ∀ s s', J.JAdm s → J.JAdm s' → (o (mix J D s s') ↔ o s'))
    (hq : ∀ s s', J.JAdm s → J.JAdm s' → q (mix J D s s') = q s)
    (hne : ∃ s, J.JAdm s ∧ o s) : Field (restrict {s | J.JAdm s} o) q = Field {s | J.JAdm s} q := by
  obtain ⟨s', hs', ho'⟩ := hne
  ext a
  constructor
  · rintro ⟨s, ⟨hs, -⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨h s s' hs hs', (ho s s' hs hs').2 ho'⟩, hq s s' hs hs'⟩

/-! Description `0` is reported to have attribute `0`; does description `1` have it? -/
namespace Examples

/-- Two pieces, `1` and `2`. -/
def P : Pres := ⟨[1, 2], [], [], [], [], [], [], []⟩

def base (p : Policy) : JInput where
  pres := P
  nDesc := 2
  cands := [[some 1], [some 2]]
  reports := [⟨0, .attr 0 0 true⟩]
  policy := [(0, p)]

def q : JQ := ⟨.tt, .attrIs 0 1 true⟩

/-- Both descriptions may refer to piece `1`. -/
def shared (p : Policy) : JInput := { base p with cands := [[some 1], [some 1]] }

/-- A constraint links the two attributes. -/
def constrained (p : Policy) : JInput := { base p with constraints := [.or (.attrIs 0 0 false) (.attrIs 0 1 true)] }

/-- Type content of `1` links the attributes of the two pieces. -/
def lawful (p : Policy) : JInput := { base p with
  interp := ⟨[⟨"T", [], [], []⟩], [], []⟩
  tdefs := [⟨"T", .atom (.attr 0 (.ext 2)), .atom (.attr 0 .bearer)⟩]
  typing := [(1, "T", [])] }

theorem verdicts :
    (base .strict).jVerdict q = .underdetermined ⟨true, true, false⟩ ∧
      ∀ J ∈ [shared, constrained, lawful], (J .record).jVerdict q = .underdetermined ⟨true, true, false⟩ ∧
        (J .strict).jVerdict q = .determined .yes := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨((base _).jointAsk_eq (by decide)).symm,
    ⟨((shared _).jointAsk_eq (by decide)).symm, ((shared _).jointAsk_eq (by decide)).symm⟩,
    ⟨((constrained _).jointAsk_eq (by decide)).symm, ((constrained _).jointAsk_eq (by decide)).symm⟩,
    ⟨((lawful _).jointAsk_eq (by decide)).symm, ((lawful _).jointAsk_eq (by decide)).symm⟩⟩

/-- Piece `1` may be missing, and description `0` may refer to nothing. -/
def unsettled (p : Policy) : JInput := { base p with pres := { P with unsettled := [1] }, cands := [[some 1, none], [some 2]] }

theorem verdicts_exists :
    (unsettled .record).jVerdict ⟨.tt, .exists_ 1⟩ = .underdetermined ⟨true, true, false⟩ ∧
      (unsettled .strict).jVerdict ⟨.tt, .exists_ 1⟩ = .determined .yes :=
  ⟨((unsettled _).jointAsk_eq (by decide)).symm, ((unsettled _).jointAsk_eq (by decide)).symm⟩

end Examples

end Cascade.Form.Joint.SeparateReferents
