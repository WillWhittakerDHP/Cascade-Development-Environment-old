import Mathlib.Data.Set.Function

/-!
# Claims scoped to the occasions at which a condition holds

The occasions at which a condition holds can differ between possible histories.  Under a law that restricts each
occasion separately and is met by some history with the readings, readings at the occasions `S` warrant a claim so
scoped exactly when it is right at the occasions read and, at every other occasion, the law itself gives the claim
wherever it admits the condition (`holdsWhile_warranted_iff`).  Carrying a claim to another condition needs a relation
between the values taken under the two (`holdsWhile_carries_iff`).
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

/-- `L` is the law and `r` a lawful history, read only at the occasions in `S`.  An occasion outside `S` counts even
when `c` fails there in `r`: another history with the same readings may satisfy `c` at it. -/
theorem holdsWhile_warranted_iff {S : Set T} {L c P : T → Set V} {r : T → V} (hr : ∀ t, r t ∈ L t) :
    (∀ h : T → V, (∀ t, h t ∈ L t) → Set.EqOn h r S → HoldsWhile c P h) ↔
      (∀ t ∈ S, r t ∈ c t → r t ∈ P t) ∧ ∀ t ∉ S, L t ∩ c t ⊆ P t := by
  classical
  refine ⟨fun H => ⟨fun t _ => H r hr (fun _ _ => rfl) t, fun t ht v hv => ?_⟩, fun H h hL hS t ht => ?_⟩
  · have := H (Function.update r t v) (fun u => ?_)
      (fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu ht) _ _) t
    · simpa [regime, hv.2] using this
    · by_cases e : u = t
      · subst e; simpa using hv.1
      · simpa [e] using hr u
  · by_cases hs : t ∈ S
    · rw [hS hs]; exact H.1 t hs (hS hs ▸ ht)
    · exact H.2 t hs ⟨hL t, ht⟩

/-- In the history `h`, every claim about the value that holds while `c` holds while `d` exactly when `h` takes no
value under `d` that it does not take under `c`.  If `c` never holds, that requires that `d` never does. -/
theorem holdsWhile_carries_iff {c d : T → Set V} {h : T → V} :
    (∀ P : Set V, HoldsWhile c (fun _ => P) h → HoldsWhile d (fun _ => P) h) ↔
      h '' regime d h ⊆ h '' regime c h :=
  ⟨fun H => Set.image_subset_iff.2 (H _ fun _ => Set.mem_image_of_mem h),
    fun H _ hP _ ht => let ⟨u, hu, e⟩ := H ⟨_, ht, rfl⟩; e ▸ hP u hu⟩

/-- `q` gives a quantity's value under each operating condition.  Readings `v` under `a` and `w` under `b` conflict
only as different readings of one condition.  Whether the quantity changed from `a` to `b` is a further question: it
compares `w` with the value that corresponds to `v` under `b`, and that correspondence has to be supplied. -/
theorem scoped_readings_compatible_iff {C Q : Type*} {a b : C} {v w : Q} :
    (∃ q : C → Q, q a = v ∧ q b = w) ↔ (a = b → v = w) := by
  classical
  refine ⟨fun ⟨q, hv, hw⟩ e => by rw [← hv, ← hw, e], fun h => ?_⟩
  by_cases e : a = b
  · exact ⟨fun _ => v, rfl, h e⟩
  · exact ⟨Function.update (fun _ => w) a v, by simp, by simp [Ne.symm e]⟩

end Cascade.Histories.Time
