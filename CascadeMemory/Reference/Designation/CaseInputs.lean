import CascadeMemory.Reference.Designation.SplitSources

/-!
# Attribution cases and native inputs

Which cases present a world that a native input admits, and a native input for each list of attribution claims
over given designation candidates, under which withdrawing a source and correcting a designation are edits of
the input.
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Cascade Cascade.Reference Cascade.Answer

/-- That a referent exists is not a condition: `toWorld` always satisfies it. -/
theorem admissible_toWorld_iff (A : Atoms) (I : InputA) (c : Case) :
    AdmissibleA A I (toWorld c) ↔ (∀ d, nativeRef c d ∈ I.candOf d) ∧
      (∀ φ ∈ I.constraints, fsemA A I.nDesc (toWorld c) I.laws [] φ) ∧
      ∀ r ∈ I.reports, reportHolds (toWorld c) r (I.policyOf r.source) :=
  ⟨fun h => ⟨h.dom, h.cons, h.rep⟩,
    fun h => ⟨h.1, fun d b _ => toWorld_denotes_exists c d b, h.2.1, h.2.2⟩⟩

/-- The absence constraint of `trapInput` is satisfiable without its description, and with `none` listed. -/
theorem absence_satisfiable (A : Atoms) :
    (∃ W, AdmissibleA A ⟨0, [], [], [], [.not (.exists_ 1)], []⟩ W) ∧ ∃ W, AdmissibleA A trapInput' W := by
  refine ⟨⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [trapInput', InputA.candOf, fsemA]
  intro d
  by_cases hd : d = 0 <;> simp [hd]

/-- The attribute that carries the coordinate a role is read against. -/
def Role.attr : Role → ℕ
  | .observed => 0
  | .intended => 1

/-- The native input of a claim list over slots `d < n` with designation candidates `cand d`.  Slots are
descriptions and candidates are bearers, existing or not, so a bearer here stands for a candidate and its
actual existence is attribute 0, not native existence. -/
def claimInput (n : ℕ) (cand : ℕ → List (Option ℕ)) (xs : List ExClaim) : InputA :=
  withReports ⟨n, (List.range n).map cand, [], [], [], []⟩
    (xs.map fun x => (⟨x.src, x.slot, x.role.attr, x.value⟩, .strict))

/-- The case a world of `claimInput` presents. -/
def readCase (W : World) : Case := ⟨W.ref, W.val 0, W.val 1, fun a => W.val (a + 2)⟩

/-- **Claim lists translate, with their updates.**  The native worlds present exactly the cases of the claim
family, for every claim list and all candidate lists, so any question on cases has the same field over
both; withdrawing a source deletes it, and correcting a designation changes only its candidate list. -/
theorem claimInput_translation (A : Atoms) (n : ℕ) (cand : ℕ → List (Option ℕ)) (xs : List ExClaim) :
    readCase '' {W | AdmissibleA A (claimInput n cand xs) W} =
        famC {c | ∀ d, c.desig d ∈ if d < n then cand d else [none]} ExClaim.holds xs ∧
      (∀ s, claimInput n cand (withdraw s xs) = editInput (claimInput n cand xs) (.delete s)) ∧
      ∀ cand', claimInput n cand' xs = { claimInput n cand xs with cands := (List.range n).map cand' } := by
  refine ⟨?_, fun s => ?_, fun _ => rfl⟩
  · have key : ∀ W : World, AdmissibleA A (claimInput n cand xs) W ↔
        (∀ d b, d < n → W.ref d = some b → W.ex b = true) ∧
          readCase W ∈ famC {c | ∀ d, c.desig d ∈ if d < n then cand d else [none]} ExClaim.holds xs := by
      intro W
      have hd : ∀ d, InputA.candOf ⟨n, (List.range n).map cand, [], [], [], []⟩ d =
          if d < n then cand d else [none] := fun d => by
        unfold InputA.candOf; split_ifs with h <;> simp [h]
      have hx : ∀ x : ExClaim, reportHolds W ⟨x.src, x.slot, x.role.attr, x.value⟩ .strict ↔
          x.holds (readCase W) := fun ⟨_, _, r, _⟩ => by cases r <;> rfl
      rw [claimInput, withReports_admissible (by simp), List.forall_mem_map]
      simp only [hx]
      exact ⟨fun h => ⟨h.1.exist, fun d => hd d ▸ h.1.dom d, h.2⟩,
        fun h => ⟨⟨fun d => (hd d).symm ▸ h.2.1 d, h.1, by simp [withReports], by simp [withReports]⟩, h.2.2⟩⟩
    ext c
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ((key W).1 hW).2
    · exact fun hc => ⟨⟨c.desig, fun _ => true, fun | 0 => c.ex | 1 => c.spec | a + 2 => c.val a⟩,
        (key _).2 ⟨fun _ _ _ _ => rfl, hc⟩, rfl⟩
  · rw [claimInput, claimInput, editInput, deleteSources_withReports, List.filter_map]
    congr 2

/-- **Independence of the roles is needed for `separated_field`.**  Where intended and actual existence are
constrained to agree, a satisfiable intended claim settles actual existence with nothing observed. -/
theorem coupled_roles_field :
    Field (famC {c | c ∈ fixedDesig 1 ∧ c.spec 1 = c.ex 1} ExClaim.holds [planned 0]) (fun c => c.ex 1) =
      {true} := by
  ext v
  constructor
  · rintro ⟨c, ⟨⟨hb, hc⟩, hx⟩, rfl⟩
    obtain ⟨k, hk, hv⟩ := hx (planned 0) (by simp)
    rw [hb] at hk; cases hk
    exact hc.symm.trans hv
  · rintro rfl
    exact ⟨uniform 1 true true, ⟨⟨fun _ => rfl, rfl⟩, by simp [ExClaim.holds, planned, uniform, Case.coord]⟩,
      rfl⟩

end Cascade.Reference.Designation
