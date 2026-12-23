import CascadeMemory.Settling.Strategies.Settleability

/-!
# Eventually settling policies with finitely many outcomes

When a policy stops on every case of a family and the tests have finitely many outcomes, every unended course of records
over the family is the run of one of its cases exactly when one stage bounds all the stopping times
(`closed_iff_uniform_bound`).  Then a policy that answers every case acceptably, as one that settles the family
eventually does, gives a well-founded strategy with that many readings (`settleable_of_uniform_bound`,
`exists_settleable_of_closed`).  With infinitely many outcomes there need be no bound (`Examples.Countdown.no_bound`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Policies.Outcomes

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {p : List O → ι ⊕ Y} {Γ : Set X} {A : Set ι}

/-- The record after `k` steps on case `c` of the policy `p`, which reads the record so far and asks a test or answers;
for two outcomes this is `Closure.run`. -/
def run (t : ι → X → O) (p : List O → ι ⊕ Y) (c : X) : ℕ → List O
  | 0 => []
  | k + 1 =>
      match p (run t p c k) with
      | .inl i => run t p c k ++ [t i c]
      | .inr _ => run t p c k

theorem run_add {c : X} {k : ℕ} {y : Y} (h : p (run t p c k) = .inr y) (d : ℕ) : run t p c (k + d) = run t p c k := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, run, ih, h]

theorem length_run_le (c : X) (k : ℕ) : (run t p c k).length ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [run]; split <;> grind

theorem closed_iff_uniform_bound [Finite O] (hstop : ∀ c ∈ Γ, ∃ k y, p (run t p c k) = .inr y) :
    (∀ h : ℕ → List O, (∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, ∀ j ≤ k, run t p c j = h j) →
      ∃ c ∈ Γ, ∀ k, run t p c k = h k) ↔ ∃ K, ∀ c ∈ Γ, ∃ y, p (run t p c K) = .inr y := by
  refine ⟨fun hcl => ?_, fun ⟨K, hK⟩ h hb => ?_⟩
  · by_contra! hno
    let S (k : ℕ) : Set X := {c | c ∈ Γ ∧ ∀ y, p (run t p c k) ≠ .inr y}
    have hS : Antitone S := antitone_nat_of_succ_le fun k c ⟨hc, h⟩ =>
      ⟨hc, fun y hy => h y (by rw [run_add hy 1]; exact hy)⟩
    have : (⨅ k, Filter.principal (S k)).NeBot := Filter.iInf_neBot_of_directed'
      (directed_of_isDirected_le fun _ _ h => Filter.principal_mono.2 (hS h)) fun k =>
        Filter.principal_neBot_iff.2 (hno k)
    let U := Ultrafilter.of (⨅ k, Filter.principal (S k))
    have hU k : ∀ᶠ c in U, c ∈ S k :=
      Ultrafilter.of_le _ (Filter.mem_iInf_of_mem k (Filter.mem_principal_self _))
    choose h _ hh using fun k => (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun r c => run t p c k = r) (List.finite_length_le O k)).1 (.of_forall fun c => ⟨_, length_run_le c k, rfl⟩)
    have hb k : ∃ c ∈ S k, ∀ j ≤ k, run t p c j = h j :=
      ((hU k).and ((Set.finite_Iic k).eventually_all.2 fun j _ => hh j)).exists
    obtain ⟨c, hc, hr⟩ := hcl h fun k =>
      let ⟨c, hc, hr⟩ := hb k; ⟨hr k le_rfl ▸ hc.2, c, hc.1, hr⟩
    obtain ⟨k, y, hy⟩ := hstop c hc
    obtain ⟨c', hc', hr'⟩ := hb k
    exact hc'.2 y (by rw [hr' k le_rfl, ← hr k, hy])
  · obtain ⟨hn, c, hc, hr⟩ := hb K
    obtain ⟨y, hy⟩ := hK c hc
    exact (hn y (hr K le_rfl ▸ hy)).elim

theorem settleable_of_uniform_bound [Nonempty Y] (hA : ∀ r i, p r = .inl i → i ∈ A) (n m : ℕ) (r : List O)
    (hr : ∀ c ∈ Γ, run t p c m = r) (h : ∀ c ∈ Γ, ∃ y, p (run t p c (m + n)) = .inr y ∧ R c y) :
    Settleable R t A n Γ := by
  induction n generalizing m r Γ with
  | zero =>
    rw [settleable_zero_iff]
    obtain rfl | ⟨c, hc⟩ := Γ.eq_empty_or_nonempty
    · exact ⟨Classical.arbitrary Y, by simp⟩
    obtain ⟨y, hy, -⟩ := h c hc
    refine ⟨y, fun c' hc' => ?_⟩
    obtain ⟨y', hy', hR⟩ := h c' hc'
    rw [Nat.add_zero, hr _ hc] at hy
    rw [Nat.add_zero, hr _ hc', hy] at hy'
    exact Sum.inr.inj hy' ▸ hR
  | succ n ih =>
    rw [settleable_succ_iff]
    cases hp : p r with
    | inr y =>
      refine .inl ⟨y, fun c hc => ?_⟩
      obtain ⟨y', hy', hR⟩ := h c hc
      rw [run_add (y := y) (hr c hc ▸ hp), hr c hc, hp] at hy'
      exact Sum.inr.inj hy' ▸ hR
    | inl i =>
      refine .inr ⟨i, hA r i hp, fun o => ih (m + 1) (r ++ [o]) (fun c hc => ?_) fun c hc => ?_⟩
      · rw [run, hr c hc.1, hp, ← hc.2]
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using h c hc.1

theorem exists_settleable_of_closed [Finite O] [Nonempty Y] (hA : ∀ r i, p r = .inl i → i ∈ A)
    (hset : ∀ c ∈ Γ, ∃ k y, p (run t p c k) = .inr y ∧ R c y)
    (hcl : ∀ h : ℕ → List O, (∀ k, (∀ y, p (h k) ≠ .inr y) ∧ ∃ c ∈ Γ, ∀ j ≤ k, run t p c j = h j) →
      ∃ c ∈ Γ, ∀ k, run t p c k = h k) : ∃ K, Settleable R t A K Γ := by
  obtain ⟨K, hK⟩ := (closed_iff_uniform_bound fun c hc => let ⟨k, y, h, _⟩ := hset c hc; ⟨k, y, h⟩).1 hcl
  refine ⟨K, settleable_of_uniform_bound hA K 0 [] (fun _ _ => rfl) fun c hc => ?_⟩
  obtain ⟨y, hy⟩ := hK c hc
  obtain ⟨k, y', hy', hR⟩ := hset c hc
  have : y' = y := Sum.inr.inj (hy'.symm.trans (by rw [← run_add hy' K, Nat.add_comm, run_add hy k, hy]))
  exact ⟨y, by rwa [Nat.zero_add], this ▸ hR⟩

namespace Examples.Countdown

/-- The single test shows the number `c`; the policy repeats it until it has been read more than `c` times. -/
def count : List ℕ → Unit ⊕ ℕ
  | [] => .inl ()
  | c :: r => if r.length < c then .inl () else .inr c

theorem run_eq {c k : ℕ} (h : k ≤ c + 1) : run (fun _ c => c) count c k = List.replicate k c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih (by omega), List.replicate_succ']
    cases k with
    | zero => rfl
    | succ k => simp [count, List.replicate_succ, show k < c by omega]

theorem no_bound : (∀ c, count (run (fun _ c => c) count c (c + 1)) = .inr c) ∧
    (¬ ∃ h : ℕ → List ℕ, ∀ k, (∀ y, count (h k) ≠ .inr y) ∧ ∃ c, ∀ j ≤ k, run (fun _ c => c) count c j = h j) ∧
    ¬ ∃ K, ∀ c, ∃ y, count (run (fun _ c => c) count c K) = .inr y := by
  have hs c : count (run (fun _ c => c) count c (c + 1)) = .inr c := by rw [run_eq le_rfl]; simp [count, List.replicate_succ]
  refine ⟨hs, fun ⟨h, hb⟩ => ?_, fun ⟨K, hK⟩ => ?_⟩
  · obtain ⟨-, c, hc⟩ := hb 1
    obtain ⟨hn, c', hc'⟩ := hb (c + 1)
    have h1 := (hc' 1 (by omega)).trans (hc 1 le_rfl).symm
    rw [run_eq (by omega), run_eq (by omega)] at h1
    obtain rfl : c' = c := by simpa using h1
    exact hn c' (hc' _ le_rfl ▸ hs c')
  · obtain ⟨y, hy⟩ := hK K
    rw [run_eq (by omega)] at hy
    cases K <;> simp [count, List.replicate_succ] at hy

end Examples.Countdown

end Cascade.Settling.Policies.Outcomes
