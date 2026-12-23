import CascadeMemory.Form.Splits.RivalRoots
import CascadeMemory.Form.Splits.AdmittedMessages
import CascadeMemory.Form.Splits.Closure.OneGate
import CascadeMemory.Inquiry.Wanted

/-!
# The gates and cuts that admitted verdicts leave open

A criterion `C` is known on an admitted family `Γ` only.  Its root spectrum is the set of pairs of a two-block cut and
a gate, AND or OR, that some total criterion agreeing with `C` on `Γ` has at its root (`mem_spectrum_iff`).  The total
criteria with one such root that agree with `C` on `Γ` are those with that root between the configurations all of them
pass and the configurations some of them pass (`completions_eq`).  So the spectrum and these two regions determine
every property that the completions share.  "The parts work together by this gate at this cut" is warranted, given
that there is some AND or OR root, exactly when one pair survives (`spectrum_subset_singleton_iff`).  Nothing finer
is: the
condition on one block is free at local states that no admitted configuration has, though it can be chosen as a
function of the marked profiles (`ProfileTrees.exists_on_profiles`), and the gate of a child needs the same test on
the family the root induces on it (`RelativeSplit.Ternary.children`).  A new case is certain to remove a root iff two
surviving roots force opposite verdicts on it (`decisive_singleton_iff`). If `Γ` splits along the cut of one of two
surviving pairs with different gates, some coordinate has no admitted verdict-changing flip
(`Closure.eq_top_of_and_or`): with a flip at each, such rivals need holes.

All completions agree on `Γ`, so to assert one root when others survive is to assert something about configurations
outside `Γ`.  In the pump example a shared discharge path passes the two configurations that are not admitted, and
dedicated paths fail them (`Examples.Pump.hole_forced`), though each of their local states occurs in admitted ones.
If the two cannot occur, the criterion warrants neither picture; only the physical connections, or a verdict on an
enlargement that can be realized, separates them.  A verdict in a changed installation bears on the old one only under
a further premise: that the parts respond to the local states already realized, in the new combinations too, as they
would have in the old installation.  Agreement on `Γ` does not give this. If instead a configuration was always
possible, `Γ` was misdescribed, and the true family may already lack a root.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots

open Cascade.DutyAssignment.Contribution (Equipped)

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {s : Setoid ι × Bool}

/-- The two-block cuts and gates (`true` for AND, `false` for OR) along which `C` splits on `Γ`.  Relative splitting
is the hull test of `ProductHull.relSplits_iff_hull`.  A criterion with neither gate at its root, such as the parity
of all coordinates, does not appear, so a single surviving pair does not exclude one. -/
def spectrum (Γ C : Set (∀ i, X i)) : Set (Setoid ι × Bool) :=
  {s | Nat.card (Quotient s.1) = 2 ∧ RelSplits (Quotient.mk s.1) Γ (if s.2 then C else Cᶜ)}

/-- The total criteria with root `s` that agree with `C` on `Γ`. -/
def completions (Γ C : Set (∀ i, X i)) (s : Setoid ι × Bool) : Set (Set (∀ i, X i)) :=
  {W | s ∈ spectrum Set.univ W ∧ W ∩ Γ = C ∩ Γ}

theorem mem_spectrum_iff : s ∈ spectrum Γ C ↔ (completions Γ C s).Nonempty := by
  constructor
  · rintro ⟨h2, P, hl, h⟩
    obtain ⟨r, _ | _⟩ := s
    · refine ⟨{x | ∀ k, P k x}ᶜ, ⟨h2, P, hl, by simp⟩, Set.ext fun x => and_congr_left fun hx => ?_⟩
      simpa using (h x hx).not.symm
    · exact ⟨{x | ∀ k, P k x}, ⟨h2, P, hl, by simp⟩, Set.ext fun x => and_congr_left fun hx => (h x hx).symm⟩
  · rintro ⟨W, ⟨h2, P, hl, h⟩, e⟩
    refine ⟨h2, P, hl, fun x hx => Iff.trans ?_ (h x trivial)⟩
    have : x ∈ C ↔ x ∈ W := by simpa [hx] using (Set.ext_iff.1 e x).symm
    split_ifs
    exacts [this, this.not]

theorem completions_eq : completions Γ C s =
    {W | s ∈ spectrum Set.univ W ∧ ⋂₀ completions Γ C s ⊆ W ∧ W ⊆ ⋃₀ completions Γ C s} := by
  refine Set.ext fun W => ⟨fun h => ⟨h.1, Set.sInter_subset_of_mem h, Set.subset_sUnion_of_mem h⟩, ?_⟩
  rintro ⟨h, h1, h2⟩
  refine ⟨h, Set.Subset.antisymm (fun x hx => ?_) fun x hx => ⟨h1 fun W' hW' => ?_, hx.2⟩⟩
  · obtain ⟨W', hW', hx'⟩ := h2 hx.1
    exact hW'.2 ▸ ⟨hx', hx.2⟩
  · exact (hW'.2.symm ▸ hx : x ∈ W' ∩ Γ).1

theorem spectrum_subset_singleton_iff :
    spectrum Γ C ⊆ {s} ↔ ∀ W, W ∩ Γ = C ∩ Γ → spectrum Set.univ W ⊆ {s} :=
  ⟨fun h W hW _ ht => h (mem_spectrum_iff.2 ⟨W, ht, hW⟩),
    fun h _ ht => let ⟨W, hW, e⟩ := mem_spectrum_iff.1 ht; h W e hW⟩

/-- Every completion of every surviving root gives the unadmitted `x` the verdict `v`: what the criterion warrants
off `Γ`, given that it has some two-block AND or OR root. -/
def JointlyForced (Γ C : Set (∀ i, X i)) (x : ∀ i, X i) (v : Prop) : Prop :=
  x ∉ Γ ∧ (spectrum Γ C).Nonempty ∧ ∀ s, ∀ W ∈ completions Γ C s, x ∈ W ↔ v

/-- Whatever the verdicts on `S`, some surviving root is lost.  These are the sets of cases sure to bear on the
organization; a set for which only some verdicts remove a root may bear on it too.  With one AND and one OR root this
is `Decides`. -/
def Decisive (Γ C S : Set (∀ i, X i)) : Prop :=
  ∀ C', C' ∩ Γ = C ∩ Γ → ¬ spectrum Γ C ⊆ spectrum (Γ ∪ S) C'

theorem decisive_singleton_iff {x : ∀ i, X i} (hx : x ∉ Γ) :
    Decisive Γ C {x} ↔ (∃ s ∈ spectrum Γ C, ∀ W ∈ completions Γ C s, x ∈ W) ∧
      ∃ s ∈ spectrum Γ C, ∀ W ∈ completions Γ C s, x ∉ W := by
  have key (C' W : Set (∀ i, X i)) (hC : C' ∩ Γ = C ∩ Γ) :
      W ∩ (Γ ∪ {x}) = C' ∩ (Γ ∪ {x}) ↔ W ∩ Γ = C ∩ Γ ∧ (x ∈ W ↔ x ∈ C') := by
    rw [← hC]
    simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun h => ⟨fun y => ?_, by simpa using h x⟩, fun ⟨h, h'⟩ y => ?_⟩
    · have := h y
      tauto
    · by_cases e : y = x
      · simpa [e] using h'
      · simpa [e] using h y
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · have hC : (C \ {x}) ∩ Γ = C ∩ Γ := Set.ext fun y => by
        have : y ∈ Γ → y ≠ x := fun hy e => hx (e ▸ hy)
        simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]; tauto
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 (h _ hC)
      exact ⟨s, hs, fun W hW => by_contra fun hxW =>
        hs' (mem_spectrum_iff.2 ⟨W, hW.1, (key _ W hC).2 ⟨hW.2, by simp [hxW]⟩⟩)⟩
    · have hC : insert x C ∩ Γ = C ∩ Γ := Set.insert_inter_of_notMem hx
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 (h _ hC)
      exact ⟨s, hs, fun W hW hxW => hs' (mem_spectrum_iff.2 ⟨W, hW.1, (key _ W hC).2 ⟨hW.2, by simp [hxW]⟩⟩)⟩
  · rintro ⟨⟨s, hs, h⟩, t, ht, h'⟩ C' hC hsub
    by_cases hxC : x ∈ C'
    · obtain ⟨W, hW, e⟩ := mem_spectrum_iff.1 (hsub ht)
      obtain ⟨e, e'⟩ := (key C' W hC).1 e
      exact h' W ⟨hW, e⟩ (e'.2 hxC)
    · obtain ⟨W, hW, e⟩ := mem_spectrum_iff.1 (hsub hs)
      obtain ⟨e, e'⟩ := (key C' W hC).1 e
      exact hxC (e'.1 (h W ⟨hW, e⟩))

/-- Which sets `J` of coordinates can be the ones with an admitted verdict-changing flip, when `C` has an AND root along
`r` and an OR root along `s`, for all sets `J` on four or more coordinates and for the set of all coordinates on any
number.  Proposed answer: all, except that when the two cuts are one and `J` meets both blocks, each block must
have at least three states (`RelativeSplit.three_values_of_and1_or1`).  Smaller sets on three coordinates are left out:
on three bits, with two different singleton blocks, flips at these two bits force one at the third. -/
def flipPatterns : Cascade.Wanted := ⟨∀ (ι : Type) [Finite ι] (X : ι → Type) [∀ i, Finite (X i)]
    [∀ i, Nontrivial (X i)] (r s : Setoid ι) (J : Set ι), Nat.card (Quotient r) = 2 → Nat.card (Quotient s) = 2 →
    (J = Set.univ ∨ 4 ≤ Nat.card ι) →
    ((∃ Γ C : Set (∀ i, X i), (r, true) ∈ spectrum Γ C ∧ (s, false) ∈ spectrum Γ C ∧ ∀ i, Equipped Γ C i ↔ i ∈ J) ↔
      (r = s → (∀ b : Quotient r, ∃ i ∈ J, Quotient.mk r i = b) →
        ∀ b : Quotient r, 3 ≤ Nat.card (∀ i : {i // Quotient.mk r i = b}, X i)))⟩

namespace Examples.Pump

open Square

theorem flips : ∀ e ∈ [((false, false, true, false), (true, false, true, false)),
      ((false, false, false, true), (false, true, false, true)),
      ((true, false, false, false), (true, false, true, false)),
      ((false, true, false, false), (false, true, false, true))],
    e.1 ∈ Γp ∧ e.2 ∈ Γp ∧ F e.1 ≠ F e.2 := by
  unfold Γp
  decide

theorem hole_forced {x : B4} (hx : x ∉ Γp) :
    (x = (true, false, false, true) ∨ x = (false, true, true, false)) ∧
      (∀ f g, AndFits row1 row2 Γp F f g → (f (row1 x) && g (row2 x)) = true) ∧
      ∀ p q, OrFits col1 col2 Γp F p q → (p (col1 x) || q (col2 x)) = false := by
  have h : x = (true, false, false, true) ∨ x = (false, true, true, false) := by
    revert x
    unfold Γp
    decide
  rw [and_forced_pass andRoot, or_forced_fail orRoot]
  refine ⟨h, ?_⟩
  unfold hull Yes No Γp
  rcases h with rfl | rfl <;> decide

end Examples.Pump

end Cascade.Form.Splits.RivalRoots
