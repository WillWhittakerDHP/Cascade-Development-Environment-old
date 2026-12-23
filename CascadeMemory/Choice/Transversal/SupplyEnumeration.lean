import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Choice.Transversal.Basic
import Mathlib.Computability.TuringMachine.Computable

/-!
# Listing the minimal supplies from explicit tables

Asking only which supplies suffice cannot list the minimal ones quickly (`pairs_two_pow_le_queries`).  The open
statement here is whether they can be listed in incremental quasi-polynomial time from the tables of the tests and of
the acceptable responses, for relations with any number of acceptable responses.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution

/-- Finite tables: which of `r` responses each of `n` situations accepts, what each of `m` tests reads there (outcomes
are named by situations, enough to give any partition), and which tests are held. -/
structure Tables where
  (n r m : ℕ)
  accept : Fin n → Fin r → Bool
  read : Fin m → Fin n → Fin n
  held : Finset (Fin m)

/-- The membership word of a set of tests. -/
def word {m : ℕ} (B : Finset (Fin m)) : List Bool := List.ofFn fun i => decide (i ∈ B)

/-- The three sizes in unary, the tables row by row with outcomes as one-hot words, and the listed supplies, each after
a mark. -/
def Tables.bits (x : Σ T : Tables, List (Finset (Fin T.m))) : List Bool :=
  ([x.1.n, x.1.r, x.1.m].flatMap fun k => List.replicate k true ++ [false]) ++
    ((List.finRange x.1.n).flatMap fun a => List.ofFn (x.1.accept a)) ++
    ((List.finRange x.1.m).flatMap fun i => (List.finRange x.1.n).flatMap fun a => word {x.1.read i a}) ++
    word x.1.held ++ x.2.flatMap fun B => true :: word B

/-- `B` is a minimal supply: beside the held tests it is sufficient, and no proper subset of it is. -/
def Tables.MinimalSupply (T : Tables) (B : Finset (Fin T.m)) : Prop :=
  Minimal (fun B : Finset (Fin T.m) =>
    Sufficient (mentionSome fun a y => T.accept a y = true) T.read (↑T.held ∪ ↑B) Set.univ) B

/-- From the tables and any list of supplies, a minimal supply not yet listed, or the answer that there is none, can be
computed in quasi-polynomial time in the length of both.  When every situation accepts one response the obstructions are
pairs and can be listed; with many responses there may be exponentially many. -/
def next_supply_quasipolynomial : Wanted := ⟨∃ (f : (Σ T : Tables, List (Finset (Fin T.m))) → List Bool) (c : ℕ)
    (M : Turing.TM2ComputableInTime Tables.bits id f), (∀ k, M.time k ≤ 2 ^ (Nat.log 2 k + 1) ^ c) ∧ ∀ T L,
      (f ⟨T, L⟩ = [] ∧ ∀ B, T.MinimalSupply B → B ∈ L) ∨ ∃ B ∉ L, T.MinimalSupply B ∧ f ⟨T, L⟩ = true :: word B⟩

end Cascade.Choice.Transversal
