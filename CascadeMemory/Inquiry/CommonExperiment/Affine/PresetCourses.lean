import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import Mathlib

/-!
# Preset courses

A preset course is a word of commands fixed in advance.  Flat obstructions each avoided by some real
preset course are avoided together by one course on any menu wide for the family: any `m + 1` distinct
settings for `m` obstructions, all real commands for countably many.  When every compatible record shows
the same readings before the last one, plans achieve no more than preset courses.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} {n : ℕ} {S : Set ℝ}

/-- The commands of a history, in order. -/
def commands : {n : ℕ} → Hist Y n → Fin n → ℝ
  | 0, _ => Fin.elim0
  | _ + 1, (h, u, _) => Fin.snoc (commands h) u

/-- The readings of a history: the initial one, then the replies. Command `k` follows readings `0, …, k`. -/
def readings : {n : ℕ} → Hist Y n → Fin (n + 1) → Y
  | 0, y => fun _ => y
  | _ + 1, (h, _, y) => Fin.snoc (readings h) y

@[simp] theorem commands_castSucc (h : Hist Y n) (u : ℝ) (y : Y) (k : Fin n) :
    commands (n := n + 1) (h, u, y) k.castSucc = commands h k := Fin.snoc_castSucc ..

@[simp] theorem commands_last (h : Hist Y n) (u : ℝ) (y : Y) :
    commands (n := n + 1) (h, u, y) (Fin.last n) = u := Fin.snoc_last ..

@[simp] theorem readings_castSucc (h : Hist Y n) (u : ℝ) (y : Y) (k : Fin (n + 1)) :
    readings (n := n + 1) (h, u, y) k.castSucc = readings h k := Fin.snoc_castSucc ..

@[simp] theorem readings_last (h : Hist Y n) (u : ℝ) (y : Y) :
    readings (n := n + 1) (h, u, y) (Fin.last (n + 1)) = y := Fin.snoc_last ..

theorem hist_ext {r s : Hist Y n} (hc : commands r = commands s) (hr : readings r = readings s) :
    r = s := by
  induction n with
  | zero => exact congrFun hr 0
  | succ n ih =>
    obtain ⟨h, u, y⟩ := r
    obtain ⟨k, v, z⟩ := s
    have e : h = k := ih (funext fun j => by simpa using congrFun hc j.castSucc)
      (funext fun j => by simpa using congrFun hr j.castSucc)
    have hu : u = v := by simpa using congrFun hc (Fin.last n)
    have hy : y = z := by simpa using congrFun hr (Fin.last (n + 1))
    rw [e, hu, hy]

theorem exists_hist (w : Fin n → ℝ) (c : Fin (n + 1) → Y) :
    ∃ r : Hist Y n, commands r = w ∧ readings r = c := by
  induction n with
  | zero => exact ⟨c 0, funext fun k => k.elim0, funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl⟩
  | succ n ih =>
    obtain ⟨h, hw, hc⟩ := ih (Fin.init w) (Fin.init c)
    exact ⟨(h, w (Fin.last n), c (Fin.last (n + 1))), by simp [commands, hw], by simp [readings, hc]⟩

theorem Follows.commands_mem {p : Plan Y S n} {r : Hist Y n} (h : Follows n p r) (k : Fin n) :
    commands r k ∈ S := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨p, f⟩ := p
    obtain ⟨g, u, y⟩ := r
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [commands_last, h.2]; exact (f g).2
    · rw [commands_castSucc]; exact ih h.1 j

/-- Every plan can be run against any prescribed sequence of readings. -/
theorem exists_follows (p : Plan Y S n) (c : Fin (n + 1) → Y) :
    ∃ r, Follows n p r ∧ readings r = c := by
  induction n with
  | zero => exact ⟨c 0, trivial, funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl⟩
  | succ n ih =>
    obtain ⟨p, f⟩ := p
    obtain ⟨h, hf, hc⟩ := ih p (Fin.init c)
    exact ⟨(h, (f h).1, c (Fin.last (n + 1))), ⟨hf, rfl⟩, by simp [readings, hc]⟩

/-- Some word of commands from `S`, fixed in advance, is the command word of no history in `P`. -/
def AvoidsPreset (S : Set ℝ) (P : Hist Y n → Prop) : Prop :=
  ∃ w : Fin n → ℝ, (∀ k, w k ∈ S) ∧ ∀ r, P r → commands r ≠ w

theorem AvoidsPreset.avoids {P : Hist Y n → Prop} (h : AvoidsPreset S P) : Avoids S P := by
  obtain ⟨w, hw, hP⟩ := h
  suffices ∃ p : Plan Y S n, ∀ r, Follows n p r → commands r = w from
    this.imp fun p hp r hr h => hP r h (hp r hr)
  clear hP P
  induction n with
  | zero => exact ⟨(), fun _ _ => funext fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (Fin.init w) fun k => hw k.castSucc
    refine ⟨(p, fun _ => ⟨w (Fin.last n), hw _⟩), ?_⟩
    rintro ⟨h, u, y⟩ ⟨hh, hu⟩
    simp only [commands, hp h hh, hu, Fin.snoc_init_self]

/-- If all records in `P` agree in every reading before the last, a plan does no better than a preset
course: the plan learns nothing before its last command. -/
theorem avoids_iff_avoidsPreset_of_late [Nonempty Y] {P : Hist Y n → Prop}
    (late : ∀ r s, P r → P s → ∀ j, j ≠ Fin.last n → readings r j = readings s j) :
    Avoids S P ↔ AvoidsPreset S P := by
  refine ⟨fun ⟨p, hp⟩ => ?_, AvoidsPreset.avoids⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → Y, ∀ r, P r → ∀ j, j ≠ Fin.last n → readings r j = c j := by
    by_cases h : ∃ r, P r
    · exact ⟨_, fun r hr => late r h.choose hr h.choose_spec⟩
    · exact ⟨fun _ => Classical.arbitrary Y, fun r hr => (h ⟨r, hr⟩).elim⟩
  obtain ⟨s, hs, hsc⟩ := exists_follows p c
  refine ⟨commands s, hs.commands_mem, fun r hr e => hp r ?_ hr⟩
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨h, u, y⟩ := r
    obtain ⟨k, v, z⟩ := s
    have hk : h = k := hist_ext (funext fun j => by simpa using congrFun e j.castSucc)
      (funext fun j => by
        have := (hc _ hr j.castSucc (Fin.castSucc_lt_last j).ne).trans (congrFun hsc j.castSucc).symm
        simpa using this)
    have hu : u = v := by simpa using congrFun e (Fin.last n)
    subst hk hu
    exact hs

variable [AddCommGroup Y] [Module ℝ Y]

theorem commands_blend (t : ℝ) (h k : Hist Y n) :
    commands (blend n t h k) = (1 - t) • commands h + t • commands k := by
  induction n with
  | zero => exact funext fun k => k.elim0
  | succ n ih =>
    obtain ⟨h, u, y⟩ := h
    obtain ⟨k, v, z⟩ := k
    refine funext (Fin.lastCases ?_ fun j => ?_) <;> simp [blend, ih]

theorem readings_blend (t : ℝ) (h k : Hist Y n) :
    readings (blend n t h k) = (1 - t) • readings h + t • readings k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h, u, y⟩ := h
    obtain ⟨k, v, z⟩ := k
    refine funext (Fin.lastCases ?_ fun j => ?_) <;> simp [blend, ih]

/-- One preset course on a menu `S` wide for the family avoids every flat obstruction exactly when each
is avoided by some preset course of real commands. -/
theorem common_course {ι : Type} (hs : Wide ι S) (P : ι → Hist Y n → Prop) (hp : ∀ i, Flat (P i)) :
    AvoidsPreset S (fun r => ∃ i, P i r) ↔ ∀ i, AvoidsPreset Set.univ (P i) := by
  -- forget the readings: a preset course is a plan for histories with trivial readings
  let Q (P : Hist Y n → Prop) (w : Hist PUnit n) : Prop := ∃ r, P r ∧ commands r = commands w
  have key (S : Set ℝ) (P : Hist Y n → Prop) : AvoidsPreset S P ↔ Avoids S (Q P) := by
    rw [avoids_iff_avoidsPreset_of_late fun _ _ _ _ _ _ => rfl]
    refine exists_congr fun w => and_congr_right fun _ => ⟨?_, fun h r hr e => ?_⟩
    · rintro h x ⟨r, hr, e⟩ hx
      exact h r hr (e.trans hx)
    · obtain ⟨x, hx, -⟩ := exists_hist w fun _ => PUnit.unit
      exact h x ⟨r, hr, e.trans hx.symm⟩ hx
  have hQ : Q (fun r => ∃ i, P i r) = fun w => ∃ i, Q (P i) w := by
    funext w; simp only [Q, ← exists_and_right, eq_iff_iff]; exact exists_comm
  simp only [key, hQ]
  refine common_plan hs _ fun i => ?_
  rintro w x ⟨r, hr, er⟩ ⟨s, hs, es⟩ t
  exact ⟨_, hp i r s hr hs t, by rw [commands_blend, commands_blend, er, es]⟩

end Cascade.Inquiry.CommonExperiment.Affine
