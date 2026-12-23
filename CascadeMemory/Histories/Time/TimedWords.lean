import CascadeMemory.Dynamics.Runs.Returns
import CascadeMemory.Histories.Equivalence.SamePresent
import Mathlib.Data.List.ReduceOption
import Pinned.BookIIIPreparation.BookIII.Source.History

/-!
# Timed histories as words

A timed history is a run, ending in a formed value, of an untimed system whose states are a date with a value and whose
labels are a dated operation or the passing of time (`exists_hist_iff_run`).  A key of the date and the value that is a
simulation of this system transports every timed history, with its dated operations and its ending key
(`exists_hist_of_keySim`).  The converse holds when the key keeps the date and operations lead to formed values
(`hist_transport_iff_keySim`), and can fail without either: no timed history ends at an unformed value, and a key that
merges dates may match an operation by a wait and then that operation.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open ASIMath ASIMath.Inquiry
open Dynamics.Runs (LTS Run)
open _root_.Cascade.Histories.Equivalence (KeySim)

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

theorem exists_hist_of_keySim {T V O K : Type} [Preorder T] {D : Dyn T V} {Ev : O → V → V → Prop} {κ : T × V → K}
    (hκ : KeySim (timed D Ev) κ) {a a' c : T} {x x' y : V} (hk : κ (a, x) = κ (a', x')) (h : Hist D Ev a c x y) :
    ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y') := by
  obtain ⟨hy, w, hw, hr⟩ := exists_hist_iff_run.1 ⟨h, rfl⟩
  obtain ⟨⟨c₁, y₁⟩, hr₁, hk₁⟩ := (Equivalence.transport_iff_keySim _ κ).2 hκ _ _ w _ hk hr
  obtain ⟨⟨c', y'⟩, hs, hk'⟩ := hκ _ _ none (c, y) hk₁ ⟨le_rfl, _, D.unit c y hy, rfl, rfl⟩
  have hs' := hs
  obtain ⟨hc, p, hp, -, e⟩ := hs
  have hy' : D.Φ y' := by
    have := D.formed hp c' hc le_rfl
    rwa [show p c' = y' from e] at this
  obtain ⟨h', e'⟩ := exists_hist_iff_run.2 ⟨hy', w ++ [none], rfl, hr₁.append (.single hs')⟩
  exact ⟨c', y', h', by simpa [List.reduceOption_append, hw] using e', hk'⟩

theorem hist_transport_iff_keySim {T V O K : Type} [PartialOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}
    {κ : T × V → K}
    (hd : ∀ s s', κ s = κ s' → s.1 = s'.1) (hE : ∀ o x y, Ev o x y → D.Φ y) :
    (∀ a a' c x x' y, κ (a, x) = κ (a', x') → ∀ h : Hist D Ev a c x y,
      ∃ c' y', ∃ h' : Hist D Ev a' c' x' y', h'.ops = h.ops ∧ κ (c, y) = κ (c', y')) ↔ KeySim (timed D Ev) κ := by
  refine ⟨fun H => ?_, fun hκ a a' c x x' y hk h => exists_hist_of_keySim hκ hk h⟩
  have le {a c x y} (h : Hist D Ev a c x y) : a ≤ c := by
    induction h with
    | done => exact le_rfl
    | seg _ hab _ _ _ ih => exact hab.trans ih
    | evt _ _ _ ih => exact ih
  have wait {a c x y} (h : Hist D Ev a c x y) (e : h.ops = []) : (timed D Ev).step (a, x) none (c, y) := by
    induction h with
    | done a x hx => exact ⟨le_rfl, _, D.unit a x hx, rfl, rfl⟩
    | seg p hab hp hx r ih =>
      obtain ⟨hbc, q, hq, hqb, hqc⟩ := ih e
      classical
      refine ⟨hab.trans hbc, fun t => if t ≤ _ then p t else q t, D.L.glue hab hbc
        (D.L.ext (fun t _ h => (if_pos h).symm) hp) (D.L.ext (fun t h _ => ?_) hq), (if_pos hab).trans hx, ?_⟩
      · split_ifs with h'
        · exact (h'.antisymm h) ▸ hqb
        · rfl
      · dsimp only at hbc ⊢
        split_ifs with h'
        · exact (h'.antisymm hbc) ▸ hqb.symm.trans (h'.antisymm hbc ▸ hqc)
        · exact hqc
    | evt => simp [Hist.ops] at e
  have still {a c x y} (h : Hist D Ev a c x y) (hc : c = a) (e : h.ops = []) : x = y := by
    obtain ⟨-, p, -, h₁, h₂⟩ := wait h e
    subst hc
    exact h₁.symm.trans h₂
  have event {a c x y t o} (h : Hist D Ev a c x y) (hc : c = a) (e : h.ops = [(t, o)]) : Ev o x y := by
    induction h with
    | done => simp [Hist.ops] at e
    | seg p hab hp hx r ih =>
      obtain rfl := hab.antisymm ((le r).trans hc.le)
      exact hx ▸ ih hc e
    | evt o' h' r _ =>
      simp only [Hist.ops, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨-, rfl⟩, e⟩ := e
      exact still r hc e ▸ h'
  rintro ⟨a, x⟩ ⟨a', x'⟩ e ⟨c, y⟩ hk hs
  match e, hs with
  | none, ⟨hac, p, hp, hx, hy⟩ =>
    obtain rfl : p c = y := hy
    obtain ⟨c', y', h', e, hk'⟩ := H _ _ _ _ _ _ hk (.seg p hac hp hx (.done c _ (D.formed hp c hac le_rfl)))
    exact ⟨_, wait h' e, hk'⟩
  | some (t, o), ⟨ht, hc, h⟩ =>
    obtain rfl : c = a := hc
    obtain ⟨c', y', h', e, hk'⟩ := H _ _ _ _ _ _ hk (.evt o h (.done c y (hE o x y h)))
    have hc' : c' = a' := (hd _ _ hk').symm.trans (hd _ _ hk)
    exact ⟨(a', y'), ⟨ht.trans (hd _ _ hk), rfl, event h' hc' e⟩, hc' ▸ hk'⟩

end Cascade.Histories.Time
