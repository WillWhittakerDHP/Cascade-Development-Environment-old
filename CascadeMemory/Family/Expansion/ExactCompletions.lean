import CascadeMemory.Family.Expansion.Limits
import Mathlib.Order.Setoid.Basic
import Mathlib.Order.Zorn

/-!
# Coarsest completions and their joint kernels

An observation matters for completion only through its kernel on the family.  On the family, `o` completes `s` for `q`
when `E ⊓ S ≤ Q` for the kernels `E`, `S`, `Q` of `o`, `s`, `q` (`resolves_pair_iff_inf_le`).  Every completion lies
below a coarsest one (`exists_coarsest_completion`), and one that forgets everything `q` forgets has joint kernel
exactly `Q ⊓ S` (`exact_of_le`); so some coarsest completion is always exact (`exists_exact_coarsest`).  All of them
are, exactly when there are no two situations with the same `s` and `q` beside an unsettled `s`-cell other than theirs
(`coarsest_exact_iff`): so it is in `Examples.XorAxis`, and not in the five points of `Examples.FinerJoint`
(`Examples.coarsest_exact_xor_not_fivePoint`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation

theorem resolves_pair_iff_inf_le {M B C A : Type} {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      Setoid.ker (Γ.restrict o) ⊓ Setoid.ker (Γ.restrict s) ≤ Setoid.ker (Γ.restrict q) :=
  resolves_pair_iff_kernel.trans
    ⟨fun h x y he => h x x.2 y y.2 he.2 he.1, fun h x hx y hy hs ho => @h ⟨x, hx⟩ ⟨y, hy⟩ ⟨ho, hs⟩⟩

variable {X : Type*} {S Q E : Setoid X}

theorem exists_coarsest_completion (h : E ⊓ S ≤ Q) :
    ∃ F, E ≤ F ∧ Maximal (fun F : Setoid X => F ⊓ S ≤ Q) F := by
  refine zorn_le_nonempty₀ {F : Setoid X | F ⊓ S ≤ Q} (fun c hc hch F hF => ?_) E h
  let G : Setoid X := ⟨fun x y => ∃ F ∈ c, F x y, fun x => ⟨F, hF, F.refl x⟩,
    fun ⟨F, hF, h⟩ => ⟨F, hF, F.symm h⟩, fun ⟨F, hF, h⟩ ⟨F', hF', h'⟩ =>
      (hch.total hF hF').elim (fun hl => ⟨F', hF', F'.trans (hl h) h'⟩)
        fun hl => ⟨F, hF, F.trans h (hl h')⟩⟩
  exact ⟨G, fun x y ⟨⟨F, hF, h⟩, hS⟩ => hc hF ⟨h, hS⟩, fun F hF x y h => ⟨F, hF, h⟩⟩

theorem exact_of_le (h : E ⊓ S ≤ Q) (hQ : Q ≤ E) : E ⊓ S = Q ⊓ S :=
  le_antisymm (le_inf h inf_le_right) (inf_le_inf_right S hQ)

theorem exists_exact_coarsest :
    ∃ F, Q ≤ F ∧ Maximal (fun F : Setoid X => F ⊓ S ≤ Q) F ∧ F ⊓ S = Q ⊓ S :=
  let ⟨F, hF, hmax⟩ := exists_coarsest_completion (S := S) (inf_le_left : Q ⊓ S ≤ Q)
  ⟨F, hF, hmax, exact_of_le hmax.1 hF⟩

theorem coarsest_exact_iff :
    (∀ E, Maximal (fun F : Setoid X => F ⊓ S ≤ Q) E → E ⊓ S = Q ⊓ S) ↔
      ¬ ∃ x y u v, x ≠ y ∧ S x y ∧ Q x y ∧ S u v ∧ ¬ Q u v ∧ ¬ S x u := by
  classical
  constructor
  · rintro h ⟨x, y, u, v, hne, hs, hq, hs', hq', hxu⟩
    -- join `u` to `x` and `v` to `y`, and coarsen
    let f : X → X := fun m => if m = u then x else if m = v then y else m
    have hyv : ¬ S y v := fun h => hxu (S.trans (S.trans hs h) (S.symm hs'))
    have hf : Setoid.ker f ⊓ S ≤ Q := by
      rintro a b ⟨hab, hS⟩
      have hab : f a = f b := hab
      simp only [f] at hab
      split_ifs at hab <;> subst_vars
      all_goals first
        | exact Q.refl _ | exact absurd rfl hne | exact absurd hS hxu | exact absurd hS hyv
        | exact absurd (S.symm hS) hxu | exact absurd (S.symm hS) hyv
    obtain ⟨F, hF, hmax⟩ := exists_coarsest_completion hf
    have hxy : F x y := (h F hmax ▸ (⟨hq, hs⟩ : (Q ⊓ S) x y) : (F ⊓ S) x y).1
    have hu : F u x := hF (show f u = f x by
      have : x ≠ u := fun e => hxu (e ▸ S.refl x)
      have : x ≠ v := fun e => hxu (e ▸ S.symm hs')
      simp [f, *])
    have hv : F y v := hF (show f y = f v by
      have : y ≠ v := fun e => hyv (e ▸ S.refl y)
      have : v ≠ u := fun e => hq' (e ▸ Q.refl u)
      have : y ≠ u := fun e => hyv (e ▸ hs')
      simp [f, *])
    exact hq' (hmax.1 ⟨F.trans (F.trans hu hxy) hv, hs'⟩)
  · intro h E hE
    refine le_antisymm (le_inf hE.1 inf_le_right) (le_inf (fun x y hxy => ?_) inf_le_right)
    by_contra hn
    -- merging the classes of `x` and `y` must confuse a pair, and its cell is not that of `x`
    let g : X → Quotient E := fun m => if E m x then ⟦y⟧ else ⟦m⟧
    have hle : E ≤ Setoid.ker g := fun a b hab => by
      have : E a x ↔ E b x := ⟨E.trans (E.symm hab), E.trans hab⟩
      simp only [Setoid.ker_def, g, this, Quotient.sound hab]
    refine hn (hE.2 (y := Setoid.ker g) (fun a b ⟨hab, hS⟩ => ?_) hle (show g x = g y by simp [g]))
    have key : ∀ {a b}, E a x → E b y → S a b → Q a b := fun {a b} ha hb hS => by_contra fun hq =>
      have hx : ¬ S x a := fun hs => hq (Q.trans (hE.1 ⟨ha, S.symm hs⟩) (Q.trans hxy.1
        (hE.1 ⟨E.symm hb, S.trans (S.symm hxy.2) (S.trans hs hS)⟩)))
      h ⟨x, y, a, b, fun e => hn (e ▸ E.refl x), hxy.2, hxy.1, hS, hq, hx⟩
    have hab : g a = g b := hab
    simp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact hE.1 ⟨E.trans ha (E.symm hb), hS⟩
    · exact key ha (E.symm (Quotient.exact hab)) hS
    · exact Q.symm (key hb (Quotient.exact hab) (S.symm hS))
    · exact hE.1 ⟨Quotient.exact hab, hS⟩

end Cascade.Family.Expansion.Refinement

namespace Cascade.Family.Expansion.Examples

theorem coarsest_exact_xor_not_fivePoint :
    (∀ E, Maximal (fun F => F ⊓ Setoid.ker XorAxis.s ≤ Setoid.ker XorAxis.q) E →
      E ⊓ Setoid.ker XorAxis.s = Setoid.ker XorAxis.q ⊓ Setoid.ker XorAxis.s) ∧
    ¬ ∀ E, Maximal (fun F => F ⊓ Setoid.ker FinerJoint.s ≤ Setoid.ker FinerJoint.q) E →
      E ⊓ Setoid.ker FinerJoint.s = Setoid.ker FinerJoint.q ⊓ Setoid.ker FinerJoint.s := by
  simp only [Refinement.coarsest_exact_iff, Setoid.ker_def]
  exact ⟨by decide, not_not.2 ⟨0, 1, 3, 4, by decide⟩⟩

end Cascade.Family.Expansion.Examples
