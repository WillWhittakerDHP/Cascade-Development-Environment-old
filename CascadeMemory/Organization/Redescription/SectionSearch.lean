import CascadeMemory.Organization.Redescription.JointLimits
import CascadeMemory.Organization.Redescription.JointRefutation
import Mathlib.Data.Fintype.Pi

/-!
# Searching for a section

Whether a coarsening has a relaxed section is decidable: it is enough to try the finitely many choices of a fine holder
for each coarse one, with every fine holder as an extra.  Having no section, even one that chooses several holders, does
not refute joint conservativity, with two old referents (`JointLimits.OpenWhole.no_multiSection`) as with one
(`LiftClosure.no_multiSection`).  Whether some checkable certificate exists exactly for the jointly conservative
coarsenings is open; it bears on the bound asked for in `refutation_bounded`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint

namespace RelaxedSection
variable {P Pc : Pres} {K : Coarsening P Pc}

theorem nonempty_relSection_iff : Nonempty (RelSection K) ↔ ∃ f : {o // o ∈ Pc.holders} → {h // h ∈ P.holders},
    relSectionB K (fun o => if ho : o ∈ Pc.holders then f ⟨o, ho⟩ else 0) P.holders = true := by
  constructor
  · rintro ⟨R⟩
    refine ⟨fun o => ⟨R.sec o, P.mem_holders.2 (R.sec_holder o (Pc.mem_holders.1 o.2)).1⟩, ?_⟩
    generalize hs : (fun o => if ho : o ∈ Pc.holders then _ else 0) = s
    have s_eq : ∀ o, Pc.isHolder o = true → s o = R.sec o := fun o ho => by simp [← hs, Pc.mem_holders.2 ho]
    have map_eq : ∀ oa, HolderOpt Pc oa → oa.map s = oa.map R.sec := fun oa h => by
      cases oa with
      | none => rfl
      | some o => simp [s_eq o (h o rfl)]
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true, optsAll_iff, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq, List.any_eq_true, decide_eq_false_iff_not, P.mem_holders, Pc.mem_holders]
    refine ⟨⟨⟨⟨fun o ho => ?_, fun h hh => ⟨hh, ?_⟩⟩, fun x hx => ?_⟩, fun oa ha oc hc => ?_⟩, fun e he => ?_⟩
    · have := R.sec_holder o ho
      grind
    · by_cases hp : Pc.isPoint h = true
      · have ho := Pc.isHolder_of_isPoint hp
        have hR := R.sec_holder h ho
        exact .inr (((s_eq h ho).trans ((K.holder _ hR.1).2 (by rwa [hR.2.1])).2.symm).trans hR.2.1)
      · simp [hp]
    · by_cases hu : x ∈ P.unsettled
      · exact .inl (.inl hu)
      · rcases R.pres x hx hu with ⟨h, hh, hxh⟩ | ⟨y, hy, hyu, h⟩
        · exact .inl (.inr ⟨h, R.extras_holder h hh, hxh⟩)
        · exact .inr ⟨y, hy, hyu, fun o ho => by have := h o ho; grind⟩
    · rw [map_eq _ ha, map_eq _ hc]
      have := R.lic oa oc ha hc
      grind
    · obtain ⟨e', he', h1, h2⟩ := R.kn e he
      exact ⟨e', he', fun o ho => by have := h1 o ho; have := h2 o ho; grind⟩
  · rintro ⟨f, hf⟩
    exact ⟨RelSection.ofCheck K _ _ hf⟩

instance : Decidable (Nonempty (RelSection K)) := decidable_of_iff _ nonempty_relSection_iff.symm

end RelaxedSection

namespace JointLimits.OpenWhole

theorem no_multiSection (fib : Nat → List Nat) (extras : List Nat) : ¬ MultiSection K fib extras := fun M => by
  obtain ⟨hne, h⟩ := M.chosen 2 (by decide)
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
  obtain rfl : g = 2 := (h g hg).2.1
  exact absurd (h 2 hg).1 (by decide)

end JointLimits.OpenWhole
end Cascade.Organization.Redescription
