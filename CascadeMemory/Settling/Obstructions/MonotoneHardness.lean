import CascadeMemory.Choice.Transversal.SupplyEnumeration
import CascadeMemory.Choice.Transversal.SufficientChoiceSize
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# Is settling hard when the rivals are monotone?

From explicit tables, settling within `n` readings is NP-complete (`DecisionComplexity`, by a reduction from set cover).
Two structured forms are open: rivals that are upper sets listed explicitly, with every comparison accessible
(`upperSets_hard`), and a monotone Boolean function given by its minimal supports, read variable by variable
(`monotoneDNF_hard`).  Both are asked as polynomial-time reductions from set cover, which is known to be NP-complete.
The first lies in NP: a settling strategy pruned to the nodes some rival enters is a certificate of polynomial size
(`exists_settles_encard_nodes_le`).  For the second it is argued, not proved here, that the problem is decidable in polynomial space and in polynomial time
for each fixed number of readings; for general circuits it is reported PSPACE-hard and for truth tables NC¹-hard.
Embedding an antichain, or a single layer, of comparisons does not give the first, since a higher comparison reports
the disjunction of the lower ones it contains.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Choice.Transversal (word)

/-- `k` in unary. -/
def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Set cover: `s` sets of `u` points and a budget `b`. -/
structure CoverInstance where
  (u s b : ℕ)
  sets : Fin s → Finset (Fin u)

/-- At most `b` of the sets cover every point. -/
def CoverInstance.Covers (I : CoverInstance) : Prop :=
  ∃ B : Finset (Fin I.s), B.card ≤ I.b ∧ ∀ x, ∃ j ∈ B, x ∈ I.sets j

def CoverInstance.bits (I : CoverInstance) : List Bool :=
  unary I.u ++ unary I.s ++ unary I.b ++ (List.finRange I.s).flatMap fun j => word (I.sets j)

/-- Some function computable in polynomial time sends each set-cover instance to an instance of `P` that holds exactly
when the cover exists. -/
def CoverReduces {α : Type} (bits : α → List Bool) (P : α → Prop) : Prop :=
  ∃ f : CoverInstance → α, Nonempty (Turing.TM2ComputableInPolyTime CoverInstance.bits bits f) ∧
    ∀ I, I.Covers ↔ P (f I)

/-- `m` rivals, each an upper set of subsets of `Fin c` listed by its members; `accept j y` says that response `y` is
acceptable for rival `j`; `n` readings. -/
structure UpperInstance where
  (c m r n : ℕ)
  rivals : Fin m → List (Finset (Fin c))
  upper : ∀ j, IsUpperSet {K | K ∈ rivals j}
  accept : Fin m → Fin r → Bool

def UpperInstance.bits (T : UpperInstance) : List Bool :=
  unary T.c ++ unary T.m ++ unary T.r ++ unary T.n ++
    (List.finRange T.m).flatMap (fun j => unary (T.rivals j).length ++ (T.rivals j).flatMap word) ++
    (List.finRange T.m).flatMap fun j => List.ofFn (T.accept j)

/-- The rivals can be settled within `n` comparisons, any comparison `K` reading whether `K` is in the rival. -/
def UpperInstance.Settles (T : UpperInstance) : Prop :=
  Settleable (fun j y => T.accept j y = true) (fun (K : Finset (Fin T.c)) j => decide (K ∈ T.rivals j)) Set.univ T.n
    Set.univ

/-- Settling explicitly listed upper sets with all comparisons accessible is NP-hard. -/
def upperSets_hard : Wanted := ⟨CoverReduces UpperInstance.bits UpperInstance.Settles⟩

/-- A monotone Boolean function of `n` variables given by its terms, and a number `d` of readings. -/
structure MonotoneDNF where
  (n d : ℕ)
  terms : List (Finset (Fin n))

def MonotoneDNF.bits (φ : MonotoneDNF) : List Bool :=
  unary φ.n ++ unary φ.d ++ φ.terms.flatMap (fun T => true :: word T) ++ [false]

/-- Its value is settled within `d` readings of variables: its decision-tree depth, the settling depth (`depth`) of
its value, is at most `d`. -/
def MonotoneDNF.DepthWithin (φ : MonotoneDNF) : Prop :=
  Settleable (fun (x : Fin φ.n → Bool) (b : Bool) => (b = true ↔ ∃ T ∈ φ.terms, ∀ i ∈ T, x i = true))
    (fun i x => x i) Set.univ φ.d Set.univ

/-- Deciding whether a monotone DNF has decision-tree depth at most `d`, with `d` in unary, is NP-hard. -/
def monotoneDNF_hard : Wanted := ⟨CoverReduces MonotoneDNF.bits MonotoneDNF.DepthWithin⟩

end Cascade.Settling.Obstructions
