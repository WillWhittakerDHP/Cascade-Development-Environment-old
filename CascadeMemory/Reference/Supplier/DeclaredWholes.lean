import Cascade.Reference.Varying

/-!
# Declared wholes are not in the answers

A listed family of suppliers declares how many wholes there are, but its members are read only at their entries.  So two
listed families with the same entries give every question the same semantic verdict, however many wholes each declares:
no verdict separates one whole with uncertain members from two wholes described under one number.  A question that ranges
over the declared wholes, as `Cascade.Answer.Readings.Pooling.Located.AllInhabited` does, has no counterpart here.  The
evaluator's scope check does read the declared number: `Cascade.Supplied.runFamily` declines a question that names an
undeclared whole (`Cascade.Supplied.runFamily_outOfScope`).  So the number can decide whether a question is answered,
not which verdict it gets.  The number that names a whole in an entry does matter: that whole `3` is one whole in all
members is declared by the shared number, and renumbering it in one member can change a verdict
(`Cascade.Reference.MembershipVerdicts.shared_number_needed`).
-/

set_option autoImplicit false

namespace Cascade.Reference.SupplierFamily

theorem semanticAnswerOver_listed_congr {w w' : ℕ} {Ts Ts' : List AtomTable}
    (h : ∀ E, E ∈ Ts.map AtomTable.entries ↔ E ∈ Ts'.map AtomTable.entries) (I : InputA) (q : Question) :
    semanticAnswerOver (listed w Ts).denote I q = semanticAnswerOver (listed w' Ts').denote I q := by
  suffices (listed w Ts).denote = (listed w' Ts').denote by rw [this]
  have key (Ts : List AtomTable) (A : Atoms) :
      (∃ T ∈ Ts, A = T.toAtoms) ↔ ∃ E ∈ Ts.map AtomTable.entries, A = Atoms.ofHolds fun k b => (k, b) ∈ E := by
    simp [AtomTable.toAtoms]
  ext A
  exact (key Ts A).trans ((exists_congr fun E => and_congr_left' (h E)).trans (key Ts' A).symm)

end Cascade.Reference.SupplierFamily
