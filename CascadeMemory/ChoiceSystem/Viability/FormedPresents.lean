import Cascade.Assembly
import CascadeMemory.ChoiceSystem.Predecessor.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Admitted conditions, formed presents and viability: a graded family

A *formed present* at an input `x` is an admitted condition with an admitted response at `x`; a
deadlocked admitted condition has none, although it is meaningful before any response is exercised.
Admission and the union over inputs of the formed presents are the first two members of a descending
family that viability theory studies (Aubin; Saint-Pierre's discrete algorithm
`K_{n+1} = {x ∈ K_n | ∃u, S(x,u) ∩ K_n ≠ ∅}`).  The formed presents *at a fixed input* are a slice of
its first stage, and the choice among these carriers changes warranted answers.

**Who chooses?**  There are at least four kernels, ∃/∀ input × ∃/∀ response, and which one fits depends
on whether the environment, the system or nondeterminism chooses.  `V (viabChoice T)` treats inputs as
controls (∃ input, ∃ response); `Inv` below is the *discriminating-kernel* pattern (∀ input, ∃ response;
Cardaliaguet), **not** Aubin's invariance kernel (∀ evolutions), which is `AInv`.  For ∃ input,
∀ response see `rviabChoice` (`ChoiceSystem/Viability/Robust.lean`).

* `Sys`: admitted conditions `adm` and a step relation indexed by inputs (supplied laws; no claim of
  physical totality).
* `formedTo T K x`: admitted, with a response on `x` into `K`.  At `K = T.adm` this is the formed present;
  at `K = Set.univ` it asks only for an enabled response.
* `viabChoice T`: the system read as a choice system (`ChoiceSystem/Predecessor/Basic.lean`): a
  choice is an input together with an admitted successor on it.  The predecessor, the graded family
  and the kernel are that general construction at `viabChoice T`, and their order-theoretic facts
  are its theorems (in namespace `Cascade.ChoiceSystem.Predecessor`):
  - `P (viabChoice T) K`: admitted with *some* input leading to an admitted condition of `K`
    (`mem_P_viabChoice_iff`);
  - `iter (viabChoice T) n`: admitted and able to respond admissibly `n` times in succession
    (`iter 0 = adm`, `mem_iter_viabChoice_succ_iff`; by `iter_succ_eq_iUnion_formedTo`,
    `iter 1 = ⋃ₓ formedTo T T.adm x`);
  - `V (viabChoice T)`: the **viability kernel**, the union of all viability domains in `adm`
    (`subset_P_viabChoice_iff`: `D ⊆ P D` says `D ⊆ adm` and every member has an admissible continuation
    inside `D`; `exists_step_of_mem_V`).
  - it is Mathlib's greatest fixed point `OrderHom.gfp (P (viabChoice T))`: itself a viability domain
    (`OrderHom.map_gfp`, read as `V ⊆ P V`), the largest (`OrderHom.le_gfp`), and a fixed point of `P`.
  - `V_sub_iter`, `iter_antitone`: it lies under the whole descending chain.
  - `V_eq_iter_of_stable`: once the chain stabilizes it equals the kernel (Saint-Pierre's stopping rule).
  - with finitely many admitted successors of each condition of the intersection, in particular with
    finitely many conditions, the kernel is the intersection of the chain
    (`Cascade.ChoiceSystem.Viability.viab_eq_iInter_of_finiteSucc`).  Without finiteness this fails: a
    condition can be formed to every finite depth and not be viable
    (`Cascade.ChoiceSystem.Viability.Examples.InfiniteBranching.viab_ne_iInter`).
  - `adm_sub_P_iff`: admission is closed under some continuation iff it equals its kernel.
* `Inv T`: the **discriminating kernel**, the conditions that can respond admissibly to every input,
  forever.  It lies in the viability kernel when some input exists (`inv_sub_viab`), in general strictly
  (`Examples.AdmittedConditions.inv_strict`).
* `AInv T`: Aubin's **invariance kernel** pattern: every response to every input stays admitted
  (existence of a response not required).  `ainv_domain`.
* `Examples.AdmittedConditions.passive_viable`: a passive condition modelled by a stay-put (stutter)
  response is viable; passivity is *not* deadlock.
* **The choice changes answers** (`Examples.AdmittedConditions.field_changes`): with one deadlocked
  admitted condition, the field of "which condition" over admitted conditions has two values, over
  formed presents one. Making every condition predictive silently removes the deadlocked or
  terminal conditions from the family a whole question is asked over.
* **Realized responses carry more than formed conditions**
  (`Examples.AdmittedConditions.response_not_function`): one formed condition, two admissible
  responses.  In a nondeterministic step the realized response must be recorded separately from the
  formed condition; where each condition and input have at most one response, those two fix it.

So *admitted condition*, *enabled condition at an input*, *n-step formed*, *viable*, *discriminating*,
*invariant* and *realized edge* are distinct carriers with explicit maps between them.  Which one a
question should be asked over is an interpretive decision that the mathematics exposes rather than
settles.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.FormedPresents

open Cascade.Answer
open Predecessor

variable {S X : Type}

/-- A relational system: admitted conditions and an input-indexed step relation.  An admitted condition is one that
could be the case, faults included, under the supplied local meanings and joint laws.  An enabled response
(`step s x s'`) is one available at an input; this says neither which response occurs nor what it accomplishes, and
a claim of contribution needs an actual response or history with its physical or causal interpretation.  Whether a
step from a condition to itself counts as operating progress or only as passive persistence is a modelling choice
about which steps are admitted; the kernels do not settle it. -/
structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable (T : Sys S X)

/-- Admitted, with a response at input `x` into `K`.  `formedTo T T.adm x` asks for an admitted response;
`formedTo T Set.univ x` asks only for an enabled one. -/
def formedTo (K : Set S) (x : X) : Set S := {s | s ∈ T.adm ∧ ∃ s', T.step s x s' ∧ s' ∈ K}

/-- The system as a choice system: a choice at `s` is an input together with an admitted successor on
it; its response set is that successor alone.  `P (viabChoice T) K` is "admitted, with some input
leading to an admitted condition of `K`"; `iter (viabChoice T) n` is `n`-step formation (`0` is
admission, `n+1` requires a response into the `n`-step formed); `V (viabChoice T)` is the viability
kernel.

One may read the formed family as a behaviour in the sense of Willems: admission and joint laws interconnect
by intersection, the coordinates a question reads are manifest and the others latent, and a division into
drive and response is chosen within the behaviour, so a response need not be a function of a drive
(`Examples.AdmittedConditions.response_not_function`); laws that each read one window can implement a
subfamily exactly when its hull adds nothing to it within the family (`Form.Splits.LocalHull.relLocal_iff`),
and otherwise the least they can implement containing it is its relative hull
(`Form.Splits.LocalHull.hull_least`). This is a heuristic correspondence only: no theorem relates the two
theories, and shift invariance and completeness of trajectories are not represented. -/
def viabChoice : ChoiceSys S (X × S) where
  adm := T.adm
  en s c := T.step s c.1 c.2 ∧ c.2 ∈ T.adm
  resp _ c := {c.2}

/-- Admitted, with every input admitting a response into `K`. -/
def preAll (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∀ x, ∃ s', T.step s x s' ∧ s' ∈ K}

/-- A discriminating domain: every member has, to every input, some response inside. -/
def InvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x, ∃ s', T.step s x s' ∧ s' ∈ D

/-- The discriminating kernel.  Aubin's invariance kernel is `AInv`. -/
def Inv : Set S := ⋃₀ {D | InvDomain T D}

theorem mem_P_viabChoice_iff {K : Set S} {s : S} :
    s ∈ P (viabChoice T) K ↔ s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ T.adm ∧ s' ∈ K := by
  constructor
  · rintro ⟨hs, ⟨x, t⟩, ⟨hst, ht⟩, hr⟩
    exact ⟨hs, x, t, hst, ht, hr rfl⟩
  · rintro ⟨hs, x, t, hst, ht, htK⟩
    exact ⟨hs, (x, t), ⟨hst, ht⟩, Set.singleton_subset_iff.2 htK⟩

/-- `n+1`-step formation requires a response into the `n`-step formed. -/
theorem mem_iter_viabChoice_succ_iff {n : ℕ} {s : S} :
    s ∈ iter (viabChoice T) (n + 1) ↔
      s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ iter (viabChoice T) n := by
  show s ∈ P (viabChoice T) (iter (viabChoice T) n) ↔ _
  rw [mem_P_viabChoice_iff]
  exact ⟨fun ⟨hs, x, t, hst, _, ht⟩ => ⟨hs, x, t, hst, ht⟩,
    fun ⟨hs, x, t, hst, ht⟩ => ⟨hs, x, t, hst, iter_antitone _ (Nat.zero_le n) ht, ht⟩⟩

/-- **Viability domains**: a set is post-fixed for the predecessor exactly when it lies inside
admission and every member has some admissible continuation inside it. -/
theorem subset_P_viabChoice_iff {D : Set S} :
    D ⊆ P (viabChoice T) D ↔ D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D := by
  constructor
  · intro h
    refine ⟨fun s hs => (h hs).1, fun s hs => ?_⟩
    obtain ⟨-, x, t, hst, -, ht⟩ := (mem_P_viabChoice_iff T).1 (h hs)
    exact ⟨x, t, hst, ht⟩
  · rintro ⟨hD, h⟩ s hs
    obtain ⟨x, t, hst, ht⟩ := h s hs
    exact (mem_P_viabChoice_iff T).2 ⟨hD hs, x, t, hst, hD ht, ht⟩

/-- Every viable condition has a continuation to a viable condition. -/
theorem exists_step_of_mem_V {s : S} (hs : s ∈ V (viabChoice T)) :
    ∃ x s', T.step s x s' ∧ s' ∈ V (viabChoice T) :=
  ((subset_P_viabChoice_iff T).1 (OrderHom.map_gfp _).ge).2 s hs

/-! ### The discriminating and the invariance kernel -/

theorem inv_domain : InvDomain T (Inv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x
    obtain ⟨s', h, h'⟩ := hD.2 s hs x
    exact ⟨s', h, D, hD, h'⟩

theorem inv_sub_viab [Nonempty X] : Inv T ⊆ V (viabChoice T) := by
  apply OrderHom.le_gfp
  refine (subset_P_viabChoice_iff T).2 ⟨(inv_domain T).1, fun s hs => ?_⟩
  obtain ⟨s', h, h'⟩ := (inv_domain T).2 s hs (Classical.arbitrary X)
  exact ⟨_, s', h, h'⟩

/-- Aubin's invariance pattern: every response to every input stays inside. -/
def AInvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x s', T.step s x s' → s' ∈ D

def AInv : Set S := ⋃₀ {D | AInvDomain T D}

theorem ainv_domain : AInvDomain T (AInv T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩ x s' h
    exact ⟨D, hD, hD.2 s hs x s' h⟩

/-! ## Examples: the choice of carrier changes answers -/

namespace Examples.AdmittedConditions

/-- Two conditions; `true` can stay, `false` is admitted but has no response (a deadlock or a terminal
condition — *not* a passive one, see `passive_viable`).  One input. -/
def T₁ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s = true ∧ s' = true⟩

theorem formed_eq : formedTo T₁ T₁.adm () = {true} := by
  ext s; cases s <;> simp [formedTo, T₁]

theorem viab_eq : V (viabChoice T₁) = {true} := by
  apply Set.Subset.antisymm
  · intro s hs
    obtain ⟨_, _, h, _⟩ := exists_step_of_mem_V T₁ hs
    simpa using h.1
  · intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact OrderHom.le_gfp _ ((subset_P_viabChoice_iff T₁ (D := {true})).2
      ⟨by simp [T₁], fun s hs => ⟨(), true, ⟨hs, rfl⟩, rfl⟩⟩) rfl

/-- **The carrier changes the warranted answer.**  "Which condition?" has two possible answers over
admitted conditions and one over formed presents. -/
theorem field_changes :
    Field T₁.adm id = {true, false} ∧ Field (formedTo T₁ T₁.adm ()) id = {true} := by
  constructor
  · ext b; cases b <;> simp [Field, T₁]
  · rw [formed_eq]; simp [Field]

/-- Two inputs; `true` survives only input `0`. -/
def T₂ : Sys Bool Bool := ⟨Set.univ, fun s x s' => s = true ∧ x = false ∧ s' = true⟩

theorem inv_strict : true ∈ V (viabChoice T₂) ∧ true ∉ Inv T₂ := by
  constructor
  · exact OrderHom.le_gfp _ ((subset_P_viabChoice_iff T₂ (D := {true})).2
      ⟨by simp [T₂], fun s hs => ⟨false, true, ⟨hs, rfl, rfl⟩, rfl⟩⟩) rfl
  · intro h
    obtain ⟨s', hs', -⟩ := (inv_domain T₂).2 true h true
    exact Bool.noConfusion hs'.2.1

/-- One condition with two admissible responses. -/
def T₃ : Sys Bool Unit := ⟨Set.univ, fun s _ _ => s = true⟩

/-- **A realized response is not a function of the formed condition**, in this nondeterministic system.  Where
each condition and input have at most one response, those two fix it, so the example supports distinguishing
enabled from realized responses in a nondeterministic step and not a further primitive in every account. -/
theorem response_not_function :
    true ∈ formedTo T₃ T₃.adm () ∧ T₃.step true () true ∧ T₃.step true () «false» := by
  refine ⟨⟨trivial, true, rfl, trivial⟩, rfl, rfl⟩

/-- A passive condition: nothing switches; each condition persists by a stay-put response. -/
def T₄ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s' = s⟩

/-- The alternating system: each condition's only response is to the other condition. -/
def T₅ : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s' = !s⟩

/-- **Passivity is not deadlock**: every condition of a stutter system is viable. -/
theorem passive_viable : V (viabChoice T₄) = Set.univ :=
  Set.eq_univ_of_forall fun s => OrderHom.le_gfp _ ((subset_P_viabChoice_iff T₄ (D := Set.univ)).2
    ⟨fun _ _ => trivial, fun s _ => ⟨(), s, rfl, trivial⟩⟩) trivial

end Examples.AdmittedConditions

end Cascade.ChoiceSystem.Viability.FormedPresents
