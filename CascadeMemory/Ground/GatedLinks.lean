import Cascade.Frontier
import Mathlib.Data.Set.Card
import CascadeMemory.Inquiry.Wanted

/-!
# A short formula with a narrow frontier for links along gated edges

The formulas built for a gated link unfold its walks as a tree or list the settings of its gates, and as one constraint
they keep every gate in the frontier.  Auxiliary bits avoid the first (`exists_linked_constraints`, in
`SharedGatedLinks`).  That they avoid both is stated in `gatedLinks_narrow`, with a construction expected to prove it.
-/

set_option autoImplicit false

namespace Cascade.Ground
open G

/-- Some walk of at least one and at most `ℓ` of the edges `es`, each a source, a target and a gate, goes from `a` to
`z`, with every gate on it true under `w`. -/
def Linked {n : ℕ} (es : List (Fin n × Fin n × G)) (ℓ : ℕ) (w : GV → ℕ) (a z : Fin n) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ ∃ s : ℕ → Fin n, s 0 = a ∧ s k = z ∧
    ∀ j < k, ∃ e ∈ es, e.1 = s j ∧ e.2.1 = s (j + 1) ∧ e.2.2.eval w = true

/-- With one exponent `c` for all lists of gated edges between `n` blobs and all step bounds: constraints `cs` over
auxiliary bits, of total size polynomial in the blobs, the edges with their gates and the step bound, which every
assignment of the other variables extends to satisfy and which make the bit `r a z` say whether `a` is linked to `z`.
So adding `cs` and reading these bits changes no answer.  When the gates of any two edges are equal or have no variable
in common, some order `vs` of the variables also keeps in the frontier, after each prefix, a number polynomial in the
blobs, the step bound and the size `g` of the largest gate, whatever the number of distinct gates.  Without that
condition the frontier also depends on how the gates share variables, and no bound on it is asked.

A routine construction should settle this; only the proof is missing.  Take the distinct gates one after another, each
followed by one bit for every pair of blobs, which says whether an edge of that pair has a true gate among those taken so
far, and which is defined from the previous such bit and the present gate.  Then take the bits of `linkConstraints` step by
step, up to the smaller of `ℓ` and `n`, with the last of these bits in place of the gates.  A prefix keeps at most the
variables of one gate, a few layers of `n ^ 2` bits and the bits `r a z`. -/
def gatedLinks_narrow : Cascade.Wanted := ⟨
  ∃ c : ℕ, ∀ (n ℓ : ℕ) (es : List (Fin n × Fin n × G)), (∀ e ∈ es, ∀ u ∈ e.2.2.vars, ∀ j, u ≠ .aux j) →
    ∃ (vs : List GV) (cs : List G) (r : Fin n → Fin n → ℕ),
      vs.Nodup ∧ (∀ g ∈ cs, ∀ u ∈ g.vars, u ∈ vs) ∧
      (∀ w : GV → ℕ, ∃ w' : GV → ℕ, (∀ u, (∀ j, u ≠ .aux j) → w' u = w u) ∧ (∀ j, w' (.aux j) ∈ [0, 1]) ∧
        ∀ g ∈ cs, g.eval w' = true) ∧
      (∀ w : GV → ℕ, (∀ g ∈ cs, g.eval w = true) → ∀ a z, w (.aux (r a z)) ≠ 0 ↔ Linked es ℓ w a z) ∧
      (cs.map size).sum ≤ (n + ℓ + (es.map fun e => e.2.2.size).sum + 2) ^ c ∧
      ((∀ e ∈ es, ∀ e' ∈ es, e.2.2 = e'.2.2 ∨ e.2.2.vars.Disjoint e'.2.2.vars) →
        ∀ g, (∀ e ∈ es, e.2.2.size ≤ g) → ∀ i,
          {u | Frontier.Problem.Needed ⟨vs, fun _ => [0, 1], cs, fun u => decide (∃ a z, u = .aux (r a z))⟩
            (vs.take i) u}.ncard ≤ (n + ℓ + g + 2) ^ c)⟩

end Cascade.Ground
