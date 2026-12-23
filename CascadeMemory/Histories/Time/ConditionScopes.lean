import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Basic

/-!
# Claims scoped to the occasions at which a condition holds

The occasions at which a condition holds can differ between possible histories.  Among any set of possible histories,
readings warrant a claim so scoped exactly when, at each occasion, it is right of every value that a possible history
with those readings takes there under the condition (`holdsWhile_of_readings_iff`).  Under a law that restricts each
occasion separately and is met by some history with the readings, readings at the occasions `S` warrant a claim so
scoped exactly when it is right at the occasions read and, at every other occasion, the law itself gives the claim
wherever it admits the condition (`holdsWhile_warranted_iff`).  Carrying a claim to another condition needs a relation
between the values taken under the two (`holdsWhile_carries_iff`), and whether a quantity changed between them depends
on which values are taken to correspond (`change_depends_on_correspondence`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {T V : Type*}

/-- The occasions of the history `h` at which the condition `c` holds.  The condition is read from the value at the
occasion, so the set varies with `h` and may be empty.  A scope fixed in advance is the case in which `c t` is all or
nothing. -/
def regime (c : T → Set V) (h : T → V) : Set T := {t | h t ∈ c t}

/-- `P` while `c`: at every occasion of `h` at which `c` holds, `P` does.  With no such occasion the claim holds
vacuously; that `c` ever holds is a further claim. -/
def HoldsWhile (c P : T → Set V) (h : T → V) : Prop := ∀ t ∈ regime c h, h t ∈ P t

/-- `H` is the set of possible histories, so its law may link occasions, as a dynamics or a least holding time does.
The readings then bear on an occasion not read through the values that they leave possible there. -/
theorem holdsWhile_of_readings_iff {S : Set T} {H : Set (T → V)} {c P : T → Set V} {r : T → V} :
    (∀ h ∈ H, Set.EqOn h r S → HoldsWhile c P h) ↔
      ∀ t, {v | ∃ h ∈ H, Set.EqOn h r S ∧ h t = v} ∩ c t ⊆ P t :=
  ⟨fun K t _ ⟨⟨h, hH, hS, e⟩, hc⟩ => e ▸ K h hH hS t (show h t ∈ c t from e ▸ hc),
    fun K h hH hS t ht => K t ⟨⟨h, hH, hS, rfl⟩, ht⟩⟩

/-- `L` is the law and `r` a lawful history, read only at the occasions in `S`.  An occasion outside `S` counts even
when `c` fails there in `r`: another history with the same readings may satisfy `c` at it.  A capacity claim, that `P`
succeeds whenever `c` holds, has this form: it ranges over every possible history and every occasion at which `c`
holds, so successes at the occasions read warrant it only if the law gives success wherever it admits `c` at all the
others. -/
theorem holdsWhile_warranted_iff {S : Set T} {L c P : T → Set V} {r : T → V} (hr : ∀ t, r t ∈ L t) :
    (∀ h : T → V, (∀ t, h t ∈ L t) → Set.EqOn h r S → HoldsWhile c P h) ↔
      (∀ t ∈ S, r t ∈ c t → r t ∈ P t) ∧ ∀ t ∉ S, L t ∩ c t ⊆ P t := by
  classical
  refine (holdsWhile_of_readings_iff (H := {h | ∀ t, h t ∈ L t})).trans
    ⟨fun K => ⟨fun t _ hc => K t ⟨⟨r, hr, fun _ _ => rfl, rfl⟩, hc⟩, fun t ht v hv => K t
      ⟨⟨Function.update r t v, fun u => ?_, fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu ht) _ _,
        by simp⟩, hv.2⟩⟩, ?_⟩
  · by_cases e : u = t
    · subst e; simpa using hv.1
    · simpa [e] using hr u
  · rintro K t _ ⟨⟨h, hL, hS, rfl⟩, hc⟩
    by_cases hs : t ∈ S
    · rw [hS hs] at hc ⊢; exact K.1 t hs hc
    · exact K.2 t hs ⟨hL t, hc⟩

/-- In the history `h`, every claim about the value that holds while `c` holds while `d` exactly when `h` takes no
value under `d` that it does not take under `c`.  If `c` never holds, that requires that `d` never does. -/
theorem holdsWhile_carries_iff {c d : T → Set V} {h : T → V} :
    (∀ P : Set V, HoldsWhile c (fun _ => P) h → HoldsWhile d (fun _ => P) h) ↔
      h '' regime d h ⊆ h '' regime c h :=
  ⟨fun H => Set.image_subset_iff.2 (H _ fun _ => Set.mem_image_of_mem h),
    fun H _ hP _ ht => let ⟨u, hu, e⟩ := H ⟨_, ht, rfl⟩; e ▸ hP u hu⟩

/-- `q` gives a quantity's value under each operating condition.  Readings `v` under `a` and `w` under `b` conflict
only as different readings of one condition. -/
theorem scoped_readings_compatible_iff {C Q : Type*} {a b : C} {v w : Q} :
    (∃ q : C → Q, q a = v ∧ q b = w) ↔ (a = b → v = w) := by
  classical
  refine ⟨fun ⟨q, hv, hw⟩ e => by rw [← hv, ← hw, e], fun h => ?_⟩
  by_cases e : a = b
  · exact ⟨fun _ => v, rfl, h e⟩
  · exact ⟨Function.update (fun _ => w) a v, by simp, by simp [Ne.symm e]⟩

/-- `v` is read under one condition and `w` under another, and `e` says which value under the second corresponds to
each value under the first; the quantity is unchanged when `e v = w`.  Whatever the two readings, equal or not, some
correspondence makes it unchanged and another makes it changed, so the readings leave the question open until `e` is
supplied. -/
theorem change_depends_on_correspondence [Nontrivial V] (v w : V) :
    (∃ e : V ≃ V, e v = w) ∧ ∃ e : V ≃ V, e v ≠ w := by
  classical
  obtain ⟨u, hu⟩ := exists_ne w
  exact ⟨⟨Equiv.swap v w, by simp⟩, ⟨Equiv.swap v u, by simpa using hu⟩⟩

end Cascade.Histories.Time
