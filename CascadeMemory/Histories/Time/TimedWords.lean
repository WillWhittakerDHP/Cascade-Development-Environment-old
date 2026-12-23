import CascadeMemory.Dynamics.Runs.Returns
import Pinned.BookIIIPreparation.BookIII.Source.History

/-!
# Timed histories as words

A timed history is a run, ending in a formed value, of an untimed system whose states are a date with a value and whose
labels are a dated operation or the passing of time (`exists_hist_iff_run`).  So what is proved of words, such as transport at a key exactly
when the key is a simulation (`Cascade.Histories.Equivalence.transport_iff_keySim`), holds of timed histories, for keys of
the date and the value together.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open ASIMath ASIMath.Inquiry
open Dynamics.Runs (LTS Run)

variable {T V O : Type} [LE T]

/-- Time passes along an admissible segment (`none`), or a dated operation occurs at its date (`some`). -/
def timed (D : Dyn T V) (Ev : O → V → V → Prop) : LTS (T × V) (Option (T × O)) where
  step
  | s, none, s' => s.1 ≤ s'.1 ∧ ∃ p, D.L.Adm s.1 s'.1 p ∧ p s.1 = s.2 ∧ p s'.1 = s'.2
  | s, some (t, o), s' => t = s.1 ∧ s'.1 = s.1 ∧ Ev o s.2 s'.2

theorem exists_hist_iff_run {D : Dyn T V} {Ev : O → V → V → Prop} {a c : T} {x y : V} {l : List (T × O)} :
    (∃ h : Hist D Ev a c x y, h.ops = l) ↔ D.Φ y ∧ ∃ w, w.reduceOption = l ∧ Run (timed D Ev) (a, x) w (c, y) := by
  constructor
  · rintro ⟨h, rfl⟩
    induction h with
    | done a x hx => exact ⟨hx, [], rfl, .nil _⟩
    | seg p hab hp hx rest ih =>
      obtain ⟨hy, w, hw, hr⟩ := ih
      exact ⟨hy, none :: w, hw, .cons ⟨hab, p, hp, hx, rfl⟩ hr⟩
    | @evt a _ _ z _ o h rest ih =>
      obtain ⟨hy, w, hw, hr⟩ := ih
      exact ⟨hy, some (a, o) :: w, congrArg (_ :: ·) hw, .cons (y := (a, z)) ⟨rfl, rfl, h⟩ hr⟩
  · rintro ⟨hy, w, rfl, hr⟩
    generalize hs : (a, x) = s at hr
    generalize hz : (c, y) = z at hr
    induction hr generalizing a x with
    | nil s =>
      cases hs.trans hz.symm
      exact ⟨.done _ _ hy, rfl⟩
    | @cons s s' z e w h _ ih =>
      subst hs
      obtain ⟨b, v⟩ := s'
      obtain ⟨r, hr⟩ := ih rfl hz
      match e, h with
      | none, ⟨hab, p, hp, hx, hv⟩ =>
        obtain rfl : p b = v := hv
        exact ⟨.seg p hab hp hx r, hr⟩
      | some (t, o), ⟨ht, hb, h⟩ =>
        obtain rfl : t = a := ht
        obtain rfl : b = t := hb
        exact ⟨.evt o h r, congrArg (_ :: ·) hr⟩

end Cascade.Histories.Time
