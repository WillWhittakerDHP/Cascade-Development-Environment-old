import Cascade.Alternatives
import CascadeMemory.Inquiry.Wanted

/-!
# Organizations with uncertain containment

An organization whose containment and component labels are partly open stands for the list of its well-formed
completions, and `Cascade.Alternatives.semanticAnswerF` gives its meaning.  That list can be exponentially long.
Whether one input of polynomial size has the same answers is open (`uncertainContainment_compact`).
-/

set_option autoImplicit false

namespace Cascade.Alternatives
open Cascade

/-- The organization `O` with the entries of `S` added: `(x, y, c)` puts `y` directly in `x`, with component label `c`.
If `y` is already in `x`, only its label changes; the first entry for a pair counts. -/
def addContainment (O : Org) (S : List (Fin O.n × Fin O.n × ℕ)) : Org where
  n := O.n
  H := { sub := fun x => (O.H.sub x ++ (S.filter (·.1 = x)).map (·.2.1)).dedup
         comp := fun x y => ((S.find? fun e => e.1 = x ∧ e.2.1 = y).map (·.2.2)).getD (O.H.comp x y)
         edge := O.H.edge }
  μ := O.μ

/-- **An organization with open containment**: `O` states what is certain, and each entry of `opn` may or may not hold.
The completions add some of the entries; a nesting that is cyclic or breaks the disjointness checks is not admitted. -/
def completions (O : Org) (opn : List (Fin O.n × Fin O.n × ℕ)) : List Org :=
  (opn.sublists.map (addContainment O)).filter (·.wellFormed)

/-- The size of an input with open containment entries, counting the lists and labels of its organization. -/
noncomputable def openSize (I : Input) (opn : List (Fin I.org.n × Fin I.org.n × ℕ)) : ℕ :=
  sizeOf I + sizeOf opn + ∑ x, (sizeOf (I.org.H.sub x) + sizeOf (I.org.μ x) + ∑ y, I.org.H.comp x y)

/-- Open containment can be stated in the inference language itself.  One translation `J` of inputs with open
containment, which does not see the question, and one translation `K` of questions, which does not see the input, are
of polynomial size and keep every answer.  The translated input has an organization without blobs, so all containment,
certain or open, is carried by its worlds, laws and constraints.  Listing the completions is excluded by the size. -/
def uncertainContainment_compact : Cascade.Wanted := ⟨
  ∃ (c : ℕ) (J : (I : Input) → List (Fin I.org.n × Fin I.org.n × ℕ) → Input) (K : Question → Question),
    (∀ q, sizeOf (K q) ≤ (sizeOf q + 2) ^ c) ∧
    ∀ (I : Input) (opn : List (Fin I.org.n × Fin I.org.n × ℕ)),
      (J I opn).org.n = 0 ∧ sizeOf (J I opn) ≤ (openSize I opn + 2) ^ c ∧
      ∀ q, (∀ O ∈ completions I.org opn, (withOrg I O).checkWF = true ∧ (withOrg I O).checkQ q = true) →
        semanticAnswer (J I opn) (K q) = semanticAnswerF I (completions I.org opn) q⟩

end Cascade.Alternatives
