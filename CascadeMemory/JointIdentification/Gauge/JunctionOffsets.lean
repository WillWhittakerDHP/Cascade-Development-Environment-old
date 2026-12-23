import CascadeMemory.JointIdentification.Gauge.TraceOffsets

/-!
# How far a junction law aligns two records

Two members meet at a junction: they have one potential there and their signed flows sum to zero
(`Assembly.Ports.Junction` with a closed supply).  Their records, kept by separate clocks, are aligned by the offsets at
which the law holds throughout.  These are the offsets of the pair-valued trace of potential and flow: from one of
them, the others differ by the periods that potential and flow have in common (`junction_aligns_iff`).  So the law
aligns the records only as far as that pair has no period, and `offset_determined_iff` says when one offset is left.  On
a proper overlap see `aligns_on_iff`.

Here `v` and `i` are the values as read, so the periods that count are those of the readings at their resolution.  A
potential and flow without a common period can still leave several offsets when their coarser readings repeat.

This is all the common time that the interaction supplies, and the law is itself a premise, as is that both records are
of one meeting at one junction.  A law that gives probabilities and excludes no pair of records excludes no offset; it
only makes some likelier than others.
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge

theorem junction_aligns_iff {G V I : Type*} [AddCommGroup G] [AddGroup I] {v v' : G → V} {i i' : G → I} {d₀ : G}
    (h : ∀ t, v (t + d₀) = v' t ∧ i (t + d₀) + i' t = 0) (d : G) :
    (∀ t, v (t + d) = v' t ∧ i (t + d) + i' t = 0) ↔
      Function.Periodic v (d - d₀) ∧ Function.Periodic i (d - d₀) := by
  have := aligns_iff (g := fun t => (v t, i t)) (f := fun t => (v' t, -i' t)) (d₀ := d₀)
    (fun t => Prod.ext (h t).1.symm (eq_neg_of_add_eq_zero_left (h t).2).symm) d
  simpa [Function.Periodic, Prod.ext_iff, forall_and, add_eq_zero_iff_eq_neg] using this

end Cascade.JointIdentification.Gauge
