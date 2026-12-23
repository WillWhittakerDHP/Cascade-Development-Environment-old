import Mathlib

/-!
# Eliminating the nodes of any network of constraints

A tree lets each node be absorbed into one neighbour.  In a network with cycles a node can still be removed: the
constraints that mention it are replaced by one constraint on the other nodes they mention, satisfied when some value of
the node satisfies them all.  This is exact for every network and every order of elimination (`sat_eliminateAll`).  If
no step involves more than `m` nodes, the eliminated one included, and no node has more than `d ≥ 1` values, then
eliminating `n` nodes from `e` constraints takes at most `(e + n) * d ^ m` evaluations of constraints
(`evaluations_le`).  To read off the values of one node, eliminate the others; the evaluations at the node are then
those of a last step that would eliminate it.
-/

set_option autoImplicit false

namespace Cascade.TreeFamily.VariableElimination

variable {K : Type} {V : K → Type}

/-- A condition on the values at the nodes of its scope. -/
structure Constraint (V : K → Type) where
  scope : Finset K
  Holds : (∀ k, V k) → Prop
  congr {x y : ∀ k, V k} : (∀ k ∈ scope, x k = y k) → (Holds x ↔ Holds y)

/-- The assignments of the network. -/
def Sat (cs : List (Constraint V)) (x : ∀ k, V k) : Prop := ∀ c ∈ cs, c.Holds x

variable [DecidableEq K]

/-- The constraints that mention `k`. -/
def bucket (k : K) (cs : List (Constraint V)) : List (Constraint V) := cs.filter (k ∈ ·.scope)

/-- The nodes involved in eliminating `k`: itself and those that share a constraint with it. -/
def involved (k : K) (cs : List (Constraint V)) : Finset K :=
  insert k ((bucket k cs).foldr (fun c s => c.scope ∪ s) ∅)

theorem scope_subset_involved {k : K} {cs : List (Constraint V)} {c : Constraint V} (hc : c ∈ bucket k cs) :
    c.scope ⊆ involved k cs := by
  refine .trans ?_ (Finset.subset_insert _ _)
  generalize bucket k cs = b at hc
  induction b with
  | nil => simp at hc
  | cons c' b ih =>
    obtain rfl | hc := List.mem_cons.1 hc
    exacts [Finset.subset_union_left, (ih hc).trans Finset.subset_union_right]

/-- Replace the constraints that mention `k` by one on the other nodes involved. -/
def eliminate (k : K) (cs : List (Constraint V)) : List (Constraint V) :=
  { scope := (involved k cs).erase k
    Holds := fun x => ∃ v, Sat (bucket k cs) (Function.update x k v)
    congr := fun {x y} h => exists_congr fun v => forall₂_congr fun c hc => c.congr fun j hj => by
      by_cases e : j = k
      · subst e; simp
      · simp [e, h j (Finset.mem_erase.2 ⟨e, scope_subset_involved hc hj⟩)] } :: cs.filter (k ∉ ·.scope)

theorem sat_eliminate (k : K) (cs : List (Constraint V)) (x : ∀ k, V k) :
    Sat (eliminate k cs) x ↔ ∃ v, Sat cs (Function.update x k v) := by
  have free (c : Constraint V) (hc : k ∉ c.scope) v : c.Holds (Function.update x k v) ↔ c.Holds x :=
    c.congr fun j hj => Function.update_of_ne (by rintro rfl; exact hc hj) _ _
  simp only [eliminate, Sat, List.forall_mem_cons, bucket, List.mem_filter, decide_eq_true_eq, and_imp]
  constructor
  · rintro ⟨⟨v, h⟩, h'⟩
    exact ⟨v, fun c hc => if hk : k ∈ c.scope then h c hc hk else (free c hk v).2 (h' c hc hk)⟩
  · rintro ⟨v, h⟩
    exact ⟨⟨v, fun c hc _ => h c hc⟩, fun c hc hk => (free c hk v).1 (h c hc)⟩

/-- Eliminate the listed nodes in order. -/
def eliminateAll : List K → List (Constraint V) → List (Constraint V)
  | [], cs => cs
  | k :: ks, cs => eliminateAll ks (eliminate k cs)

theorem sat_eliminateAll : ∀ (ks : List K) (cs : List (Constraint V)) (x : ∀ k, V k),
    Sat (eliminateAll ks cs) x ↔ ∃ y, (∀ k ∉ ks, y k = x k) ∧ Sat cs y
  | [], cs, x => ⟨fun h => ⟨x, fun _ _ => rfl, h⟩, fun ⟨y, h, hy⟩ => funext (fun k => h k (by simp)) ▸ hy⟩
  | k :: ks, cs, x => by
    simp only [eliminateAll, sat_eliminateAll ks, sat_eliminate]
    constructor
    · rintro ⟨y, h, v, hy⟩
      refine ⟨_, fun j hj => ?_, hy⟩
      rw [List.mem_cons, not_or] at hj
      rw [Function.update_of_ne hj.1, h j hj.2]
    · rintro ⟨y, h, hy⟩
      refine ⟨Function.update y k (if k ∈ ks then y k else x k), fun j hj => ?_, y k, by simpa using hy⟩
      by_cases e : j = k
      · subst e; simp [hj]
      · rw [Function.update_of_ne e, h j (by simp [e, hj])]

variable [∀ k, Fintype (V k)]

/-- The evaluations of constraints when each step tests every constraint that mentions the node at every assignment of
the nodes involved. -/
def evaluations : List K → List (Constraint V) → ℕ
  | [], _ => 0
  | k :: ks, cs => (∏ j ∈ involved k cs, Fintype.card (V j)) * (bucket k cs).length + evaluations ks (eliminate k cs)

/-- The largest number of nodes involved in one step, one more than the width of the elimination order. -/
def maxInvolved : List K → List (Constraint V) → ℕ
  | [], _ => 0
  | k :: ks, cs => max (involved k cs).card (maxInvolved ks (eliminate k cs))

theorem evaluations_le {d : ℕ} (h1 : 1 ≤ d) (hd : ∀ k, Fintype.card (V k) ≤ d) :
    ∀ (ks : List K) (cs : List (Constraint V)),
    evaluations ks cs ≤ (cs.length + ks.length) * d ^ maxInvolved ks cs
  | [], _ => Nat.zero_le _
  | k :: ks, cs => by
    set D := d ^ maxInvolved (k :: ks) cs
    have h₁ : ∏ j ∈ involved k cs, Fintype.card (V j) ≤ D :=
      (Finset.prod_le_pow_card _ _ _ fun j _ => hd j).trans (Nat.pow_le_pow_right h1 (le_max_left _ _))
    have h₂ := (evaluations_le h1 hd ks (eliminate k cs)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right (involved k cs).card _)))
    have h₃ : (bucket k cs).length + (eliminate k cs).length = cs.length + 1 := by
      have := List.length_eq_length_filter_add (l := cs) (k ∈ ·.scope)
      simp only [eliminate, bucket, List.length_cons, decide_not]
      omega
    calc _ ≤ D * (bucket k cs).length + ((eliminate k cs).length + ks.length) * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂
      _ = ((bucket k cs).length + (eliminate k cs).length + ks.length) * D := by ring
      _ = _ := by rw [h₃, List.length_cons]; ring

end Cascade.TreeFamily.VariableElimination
