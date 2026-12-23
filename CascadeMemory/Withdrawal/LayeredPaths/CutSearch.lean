import CascadeMemory.Withdrawal.LayeredPaths.TwoWayMessages
import CascadeMemory.Withdrawal.LayeredPaths.ReachFormulas

/-!
# Finding a report on which two withdrawals differ, cut by cut

One side holds a withdrawal `W` under which the layered path is available, the other a withdrawal `Z` under which it is
not, and they must agree on a report in `W` but not in `Z`: the game whose cost is the least depth of a monotone formula
for availability (Karchmer and Wigderson, 1990; cited, not proved here). The first side fixes a path available under
`W`; at a layer `l` the second side holds the values that paths from `lo` reach with their first `l` links available
under `Z` (`Layered.Seg Z 0 l S.lo`, the segments of `Layered.availFormula`), the message about `Z` at the cut `l`.
Bisecting the layers, the first side names its value at the middle layer in `c` bits and the second answers in one bit
whether it lies in that message. After `Nat.clog 2 n` rounds they hold a link whose first value is reached and whose
second is not, so its blocker set lies in `W` and not in `Z`, and the second side names a report of it in `b` bits. Only
internal layers are ever named, the end values `lo` and `ro` being known to both, so the code `enc` need be injective
only there: with blocker sets of at most `2 ^ b` reports, `Nat.clog 2 n * (c + 1) + b` bits suffice
(`Layered.exists_cut_search`). The exchange is the bisection itself: the first side's words are the values of one path
available under `W`, and every search bit of the second side is its message at the cut (`Layered.cutAnswer`). Internal
layers of at most `k` values have such a code in `c = Nat.clog 2 k` bits (`Layered.exists_internal_code`, `k = 1`
included, with `c = 0`), so under the hypotheses of `Layered.availFormula`, internal size at most `k` and blocker sets
of at most `β` reports, `b = Nat.clog 2 β` gives its depth `Nat.clog 2 n * (Nat.clog 2 k + 1) + Nat.clog 2 β`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

namespace Messages.Exchange

variable {X Y Z : Type*}

/-- The side that sees `x` sends the `c` bits `m x`, and the exchange goes on with them. -/
def sendLeft : (c : ℕ) → (X → Fin c → Bool) → ((Fin c → Bool) → Exchange X Y Z) → Exchange X Y Z
  | 0, _, next => next Fin.elim0
  | c + 1, m, next => .left (m · 0) fun b => sendLeft c (fun x => Fin.tail (m x)) fun w => next (Fin.cons b w)

/-- The side that sees `y` sends the `c` bits `m y`, and the exchange goes on with them. -/
def sendRight : (c : ℕ) → (Y → Fin c → Bool) → ((Fin c → Bool) → Exchange X Y Z) → Exchange X Y Z
  | 0, _, next => next Fin.elim0
  | c + 1, m, next => .right (m · 0) fun b => sendRight c (fun y => Fin.tail (m y)) fun w => next (Fin.cons b w)

theorem run_sendLeft (c : ℕ) (m : X → Fin c → Bool) (next : (Fin c → Bool) → Exchange X Y Z) (x : X) (y : Y) :
    (sendLeft c m next).run x y = (next (m x)).run x y := by
  induction c with
  | zero => simp only [sendLeft]; congr 2; exact Subsingleton.elim _ _
  | succ c ih => simp [sendLeft, run, ih, Fin.cons_self_tail]

theorem run_sendRight (c : ℕ) (m : Y → Fin c → Bool) (next : (Fin c → Bool) → Exchange X Y Z) (x : X) (y : Y) :
    (sendRight c m next).run x y = (next (m y)).run x y := by
  induction c with
  | zero => simp only [sendRight]; congr 2; exact Subsingleton.elim _ _
  | succ c ih => simp [sendRight, run, ih, Fin.cons_self_tail]

theorem depth_sendLeft_le (c : ℕ) (m : X → Fin c → Bool) (next : (Fin c → Bool) → Exchange X Y Z) {d : ℕ}
    (h : ∀ w, (next w).depth ≤ d) : (sendLeft c m next).depth ≤ c + d := by
  induction c generalizing d with
  | zero => simpa [sendLeft] using h _
  | succ c ih =>
    have h0 := ih (fun x => Fin.tail (m x)) (fun w => next (Fin.cons false w)) fun _ => h _
    have h1 := ih (fun x => Fin.tail (m x)) (fun w => next (Fin.cons true w)) fun _ => h _
    simp only [sendLeft, depth]; omega

theorem depth_sendRight_le (c : ℕ) (m : Y → Fin c → Bool) (next : (Fin c → Bool) → Exchange X Y Z) {d : ℕ}
    (h : ∀ w, (next w).depth ≤ d) : (sendRight c m next).depth ≤ c + d := by
  induction c generalizing d with
  | zero => simpa [sendRight] using h _
  | succ c ih =>
    have h0 := ih (fun x => Fin.tail (m x)) (fun w => next (Fin.cons false w)) fun _ => h _
    have h1 := ih (fun x => Fin.tail (m x)) (fun w => next (Fin.cons true w)) fun _ => h _
    simp only [sendRight, depth]; omega

/-- Bisection of the positions from `a` to `b`, known to carry the words `sa` and `sb`: the side that sees `x` sends its
word `u x m` at the middle `m`, the side that sees `y` answers `A y m` of it, and the part kept is the one whose ends
are answered `true` and `false`.  At the end `fin` receives a position and the words there and one further on. -/
def bisect {c : ℕ} {Z : Type*} (u : X → ℕ → Fin c → Bool) (A : Y → ℕ → (Fin c → Bool) → Bool)
    (fin : ℕ × (Fin c → Bool) × (Fin c → Bool) → Exchange X Y Z) :
    ℕ → ℕ → ℕ → (Fin c → Bool) → (Fin c → Bool) → Exchange X Y Z
  | 0, a, _, sa, sb => fin (a, sa, sb)
  | k + 1, a, b, sa, sb => if b ≤ a + 1 then fin (a, sa, sb) else
      sendLeft c (u · ((a + b) / 2)) fun s => .right (A · ((a + b) / 2) s) fun bit =>
        if bit then bisect u A fin k ((a + b) / 2) b s sb else bisect u A fin k a ((a + b) / 2) sa s

theorem depth_bisect_le {c d : ℕ} (u : X → ℕ → Fin c → Bool) (A : Y → ℕ → (Fin c → Bool) → Bool)
    (fin : ℕ × (Fin c → Bool) × (Fin c → Bool) → Exchange X Y Z) (hd : ∀ r, (fin r).depth ≤ d) (k a b : ℕ)
    (sa sb : Fin c → Bool) : (bisect u A fin k a b sa sb).depth ≤ k * (c + 1) + d := by
  induction k generalizing a b sa sb with
  | zero => simpa [bisect] using hd _
  | succ k ih =>
    simp only [bisect]
    split_ifs
    · exact (hd _).trans (by omega)
    · refine (depth_sendLeft_le _ _ _ (d := k * (c + 1) + d + 1) fun s => ?_).trans (le_of_eq (by ring))
      simp only [depth, Bool.false_eq_true, if_true, if_false]
      have := ih ((a + b) / 2) b s sb
      have := ih a ((a + b) / 2) sa s
      omega

theorem run_bisect {c : ℕ} (u : X → ℕ → Fin c → Bool) (A : Y → ℕ → (Fin c → Bool) → Bool)
    (fin : ℕ × (Fin c → Bool) × (Fin c → Bool) → Exchange X Y Z) (x : X) (y : Y) (k a b : ℕ) (hab : a < b)
    (hk : b ≤ a + 2 ^ k) (hA : A y a (u x a) = true) (hB : A y b (u x b) = false) :
    ∃ i, a ≤ i ∧ i < b ∧ A y i (u x i) = true ∧ A y (i + 1) (u x (i + 1)) = false ∧
      (bisect u A fin k a b (u x a) (u x b)).run x y = (fin (i, u x i, u x (i + 1))).run x y := by
  induction k generalizing a b with
  | zero =>
    obtain rfl : b = a + 1 := by simp at hk; omega
    exact ⟨a, le_rfl, by omega, hA, hB, rfl⟩
  | succ k ih =>
    simp only [bisect]
    split_ifs with h1
    · obtain rfl : b = a + 1 := by omega
      exact ⟨a, le_rfl, by omega, hA, hB, rfl⟩
    rw [run_sendLeft]
    by_cases hm : A y ((a + b) / 2) (u x ((a + b) / 2)) = true
    · simp only [run, hm, if_true]
      obtain ⟨i, h1, h2, h3, h4, h5⟩ := ih ((a + b) / 2) b (by omega) (by rw [pow_succ] at hk; omega) hm hB
      exact ⟨i, by omega, h2, h3, h4, h5⟩
    · rw [Bool.not_eq_true] at hm
      simp only [run, hm, Bool.false_eq_true, if_false]
      obtain ⟨i, h1, h2, h3, h4, h5⟩ := ih a ((a + b) / 2) (by omega) (by rw [pow_succ] at hk; omega) hA hm
      exact ⟨i, h1, by omega, h3, h4, h5⟩

end Messages.Exchange

namespace Layered

open Messages Exchange

variable {n : ℕ} {ρ : Type*} (S : Layered n ρ)

theorem exists_internal_code {k : ℕ} (hk : S.InternalCardLe k) :
    ∃ enc : ∀ l, S.V l → Fin (Nat.clog 2 k) → Bool, ∀ l, l ≠ 0 → l ≠ Fin.last n → Function.Injective (enc l) := by
  classical
  have hc (l : Fin (n + 1)) (h : l ≠ 0 ∧ l ≠ Fin.last n) :
      Fintype.card (S.V l) ≤ Fintype.card (Fin (Nat.clog 2 k) → Bool) := by
    simpa using (hk l h.1 h.2).trans (Nat.le_pow_clog one_lt_two k)
  refine ⟨fun l => if h : l ≠ 0 ∧ l ≠ Fin.last n then (Function.Embedding.nonempty_of_card_le (hc l h)).some
    else fun _ _ => false, fun l h0 hn => ?_⟩
  simp only [dif_pos (And.intro h0 hn)]
  exact Function.Embedding.injective _

/-- The answer of the side holding `Z` at layer `l` to the word `s`: at an internal layer, whether `s` codes a value
there that a path from `lo` reaches with its first `l` links available under `Z` (`Seg Z 0 l S.lo`), its message at the
cut `l`; at the first layer `true` and from the last on `false`, the answers for the known end values. -/
noncomputable def cutAnswer {c : ℕ} (enc : ∀ l, S.V l → Fin c → Bool) (Z : Finset ρ) (l : ℕ) (s : Fin c → Bool) :
    Bool :=
  if l = 0 then true else
    if h : l < n then
      @decide (∃ x : S.V ⟨l, Nat.lt_succ_of_lt h⟩, enc _ x = s ∧ S.Seg Z 0 _ S.lo x) (Classical.dec _)
    else false

theorem exists_cut_search [DecidableEq ρ] {c b : ℕ} (enc : ∀ l, S.V l → Fin c → Bool)
    (henc : ∀ l, l ≠ 0 → l ≠ Fin.last n → Function.Injective (enc l)) (hb : ∀ i x y, (S.B i x y).card ≤ 2 ^ b) :
    ∃ (u : Finset ρ → ℕ → Fin c → Bool) (fin : ℕ × (Fin c → Bool) × (Fin c → Bool) → Exchange (Finset ρ) (Finset ρ)
      (Option ρ)),
      (∀ W, S.Avail W → ∃ p : S.Path, S.Avl W p ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro ∧
        ∀ l : Fin (n + 1), u W l = enc l (p l)) ∧
      (bisect u (S.cutAnswer enc) fin (Nat.clog 2 n) 0 n (enc 0 S.lo) (enc (Fin.last n) S.ro)).depth ≤
        Nat.clog 2 n * (c + 1) + b ∧
      ∀ W Z, S.Avail W → ¬ S.Avail Z → ∃ r ∈ W, r ∉ Z ∧
        (bisect u (S.cutAnswer enc) fin (Nat.clog 2 n) 0 n (enc 0 S.lo) (enc (Fin.last n) S.ro)).run W Z = some r := by
  classical
  -- a word at layer `l` is read as the value there of a path between the ends, which it determines
  let dec (l : Fin (n + 1)) (s : Fin c → Bool) : Option (S.V l) :=
    if h : ∃ x, enc l x = s ∧ ∃ p : S.Path, p 0 = S.lo ∧ p (Fin.last n) = S.ro ∧ p l = x then some h.choose else none
  have dec_enc (l : Fin (n + 1)) (p : S.Path) (hp0 : p 0 = S.lo) (hpn : p (Fin.last n) = S.ro) :
      dec l (enc l (p l)) = some (p l) := by
    have h : ∃ x, enc l x = enc l (p l) ∧ ∃ q : S.Path, q 0 = S.lo ∧ q (Fin.last n) = S.ro ∧ q l = x :=
      ⟨p l, rfl, p, hp0, hpn, rfl⟩
    simp only [dec, dif_pos h, Option.some.injEq]
    obtain ⟨he, q, hq0, hqn, hql⟩ := h.choose_spec
    rcases eq_or_ne l 0 with rfl | h0
    · rw [← hql, hq0, hp0]
    rcases eq_or_ne l (Fin.last n) with rfl | hn
    · rw [← hql, hqn, hpn]
    exact henc l h0 hn he
  -- the side holding `W` sends the values of a path available under `W`
  let u (W : Finset ρ) (l : ℕ) : Fin c → Bool :=
    if h : S.Avail W ∧ l < n + 1 then enc ⟨l, h.2⟩ (h.1.choose ⟨l, h.2⟩) else fun _ => false
  let A := S.cutAnswer enc
  -- the blocker set of the link from layer `r.1` between the values with these words
  let blk (r : ℕ × (Fin c → Bool) × (Fin c → Bool)) : Finset ρ :=
    if h : r.1 < n then (match dec (Fin.castSucc ⟨r.1, h⟩) r.2.1, dec (Fin.succ ⟨r.1, h⟩) r.2.2 with
      | some x, some y => S.B ⟨r.1, h⟩ x y
      | _, _ => ∅) else ∅
  have card r : Fintype.card (blk r) ≤ Fintype.card (Fin b → Bool) := by
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, blk]
    split_ifs
    · split
      · exact hb _ _ _
      · simp
    · simp
  let e r : blk r ↪ (Fin b → Bool) := (Function.Embedding.nonempty_of_card_le (card r)).some
  let fin r : Exchange (Finset ρ) (Finset ρ) (Option ρ) :=
    sendRight b (fun Z => if h : ∃ t ∈ blk r, t ∉ Z then e r ⟨h.choose, h.choose_spec.1⟩ else fun _ => false)
      fun w => .done (if h : ∃ t, e r t = w then some h.choose.1 else none)
  refine ⟨u, fin, fun W hW => ?_,
    (depth_bisect_le u A fin (d := b) (fun r => by simpa using depth_sendRight_le _ _ _ (d := 0) fun _ => le_rfl) _ _ _
      _ _), fun W Z hW hZ => ?_⟩
  · obtain ⟨hP, hP0, hPn⟩ := hW.choose_spec
    exact ⟨hW.choose, hP, hP0, hPn, fun l => by simp only [u, dif_pos (And.intro hW l.isLt)]⟩
  obtain ⟨hP, hP0, hPn⟩ := hW.choose_spec
  have : ∀ l, Nonempty (S.V l) := fun l => ⟨hW.choose l⟩
  have hu (l : ℕ) (h : l < n + 1) : u W l = enc ⟨l, h⟩ (hW.choose ⟨l, h⟩) := by simp only [u, dif_pos (And.intro hW h)]
  have hn : 0 < n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    exact hZ ⟨_, fun i => i.elim0, hP0, hPn⟩
  -- at each layer the answer to the word sent is whether the value of the path is reached under `Z`
  have hA (l : ℕ) (h : l < n + 1) : A Z l (u W l) = decide (S.Seg Z 0 ⟨l, h⟩ S.lo (hW.choose ⟨l, h⟩)) := by
    rw [hu l h]
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [A, cutAnswer]
      symm; apply decide_eq_true
      exact ⟨_, hP0, rfl, fun i _ h => absurd h (not_le.2 i.succ_pos)⟩
    by_cases hln : l < n
    · simp only [A, cutAnswer, if_neg (Nat.pos_iff_ne_zero.1 hl0), dif_pos hln]
      refine decide_eq_decide.2 ⟨fun ⟨x', h1, h2⟩ => ?_, fun h => ⟨_, rfl, h⟩⟩
      rwa [henc _ (fun h' => by simp [Fin.ext_iff] at h'; omega) (fun h' => by simp [Fin.ext_iff] at h'; omega) h1]
        at h2
    · obtain rfl : l = n := by omega
      simp only [A, cutAnswer, if_neg (Nat.pos_iff_ne_zero.1 hl0), dif_neg hln]
      symm; apply decide_eq_false
      exact fun ⟨p, hp0, hpn, hp⟩ => hZ ⟨p, fun i => hp i (Fin.zero_le _) (Fin.le_last _), hp0, hpn.trans hPn⟩
  have e0 : enc 0 S.lo = u W 0 := by rw [hu 0 (by omega)]; exact congrArg _ hP0.symm
  have en : enc (Fin.last n) S.ro = u W n := by rw [hu n (by omega)]; exact congrArg _ hPn.symm
  have h0 : A Z 0 (u W 0) = true := by simp [A, cutAnswer]
  have hlast : A Z n (u W n) = false := by simp [A, cutAnswer, Nat.pos_iff_ne_zero.1 hn]
  rw [e0, en]
  obtain ⟨i, -, hi, h1, h2, hrun⟩ := run_bisect u A fin W Z _ 0 n hn (by simpa using Nat.le_pow_clog one_lt_two n) h0
    hlast
  rw [hrun, run_sendRight]
  let j : Fin n := ⟨i, hi⟩
  rw [hA i (by omega)] at h1
  rw [hA (i + 1) (by omega)] at h2
  have hr1 : S.Seg Z 0 j.castSucc S.lo (hW.choose j.castSucc) := of_decide_eq_true h1
  have hr2 : ¬ S.Seg Z 0 j.succ S.lo (hW.choose j.succ) := of_decide_eq_false h2
  have hblk : blk (i, u W i, u W (i + 1)) = S.B j (hW.choose j.castSucc) (hW.choose j.succ) := by
    have d1 : dec j.castSucc (enc ⟨i, by omega⟩ (hW.choose ⟨i, by omega⟩)) = some (hW.choose j.castSucc) :=
      dec_enc _ _ hP0 hPn
    have d2 : dec j.succ (enc ⟨i + 1, by omega⟩ (hW.choose ⟨i + 1, by omega⟩)) = some (hW.choose j.succ) :=
      dec_enc _ _ hP0 hPn
    rw [hu i (by omega), hu (i + 1) (by omega)]
    refine (dif_pos hi).trans ?_
    dsimp only
    rw [d1, d2]
  obtain ⟨t, ht, htZ⟩ := Finset.not_subset.1 fun h => hr2 <|
    (S.seg_split (Fin.zero_le _) Fin.castSucc_lt_succ.le _ _).2 ⟨_, hr1, (S.seg_link Z j _ _).2 ⟨(hP j).1, h⟩⟩
  have hex : ∃ t ∈ blk (i, u W i, u W (i + 1)), t ∉ Z := ⟨t, hblk ▸ ht, htZ⟩
  have hd : ∃ t', e _ t' = e (i, u W i, u W (i + 1)) ⟨hex.choose, hex.choose_spec.1⟩ := ⟨_, rfl⟩
  refine ⟨hex.choose, (hP j).2 (hblk ▸ hex.choose_spec.1), hex.choose_spec.2, ?_⟩
  simp only [run, dif_pos hex, dif_pos hd, (e _).injective hd.choose_spec]

end Layered

end Cascade.Withdrawal.LayeredPaths
