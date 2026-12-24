import CascadeMemory.Settling.Remedies.ProtectedTests

/-!
# Routes through valves, and tests that keep an outlet supplied

`ends e` is the pair of points that valve `e` joins, and `Route ends A u v` says that open valves of `A` lead from `u`
to `v`, in either direction through each.  A valve may join the same two points as another.

**After an operation.**  Opening `e` gives a route between two points iff there was one, or the two ends of `e` were
joined one to each of them (`route_insert_iff`).  Let an operation open some valves that have both ends in `S`.  Two states of the
other valves give the same answers to every route question between points of `S` after every such operation iff they join
the same points of `S` (`route_union_congr_iff`).  If any two points of `S` are the ends of some valve, two states give
the same answers about two given points `u` and `v` of `S` after every such operation iff both join `u` and `v`, or
neither does and they join the same points of `S` (`route_union_congr_pair_iff`).  With fewer valves less can suffice
(`Limits.FewValves.same_answers`).

So which points of `S` are joined is a sufficient record of the other valves only while these stay as they are.  For
graphs, equal joins between all points survive any addition of edges
(`Cascade.Dynamics.FutureEquivalence.EdgeDeletion.additions_preserve`), but not a removal: a chain and a triangle join
the same points (`Cascade.Dynamics.FutureEquivalence.EdgeDeletion.Examples.ChainTriangle.same_present`) until one edge
is removed from both (`Cascade.Dynamics.FutureEquivalence.EdgeDeletion.Examples.ChainTriangle.deletion_separates`).

**Cases and records.**  A case `x` consists of the valves open at the start and the valves that do not answer commands,
stuck or out of reach; it never changes.  A record `(T, B)` says that the valves of `T` have been commanded, each last to
its position in `B`.  Then `after (T, B) x` are the valves open: those of `T` that answer stand as in `B`, all others as
at the start.  With `T = ∅` this is the installation as found, and with `T` all valves a complete setting.  Every finite
sequence of commands to single valves leaves such a record, the same in every case (`exists_record`).  Once all valves
of `T` are commanded to `B`, earlier commands to valves of `T` leave no trace (`after_after`, `after_opened`).

Let `Q` be a monotone question about the valves open at the start, such as whether there was a route, and let the valves
of `T` have been commanded.  Let nothing be known in advance, neither the starting positions nor which valves answer.
Then the valves open at all records `(T', B)` with `T ⊆ T'` settle `Q` iff `Q` holds at `(T, ∅)` or fails at
`(T, univ)`, and then the answers to `Q` at these two records settle it already (`before_settled_tfae`).  This condition
is still necessary when it is known which valves do not answer, for any `Q` (`before_settled_stuck_known`).  If nothing
has been commanded, both records are the installation as found, and `Q` is settled.

**Keeping an outlet supplied.**  Carry out a record `(T, B)` by commanding the valves of `T` singly, those of `B` before
the others.  In every case where the outlet is supplied before the first command and after the last, it is supplied
after each (`protected_order`, for any monotone condition).  The order does not depend on the case, any order within the
two groups will do, and with finitely many valves there is such an order for every record (`exists_order`).

A test `((T, B), p, q)` brings the installation to the record `(T, B)` and reads whether `p` and `q` are joined.  With
`T = ∅` it is a look.  When the valves of `T₀` have been commanded, the tests with `T₀ ⊆ T` remain, and a strategy is
safe if each of its tests supplies the outlet at its record in every case then live.  `SettleableUnderSupply` says that
a safe strategy settles the question within an allowance of tests, starting when the valves of `T₀` have been
commanded.  With `T₀` all valves its tests are the complete settings.  What is settleable later is settleable earlier,
and so is every part of the family (`SettleableUnderSupply.mono`).  Safety is about the records and says nothing about
the moments between two of them.  If in one of its cases the outlet is supplied before the first command, and the
records that a safe strategy uses in that case are carried out singly in such orders, the outlet is supplied there after
every single command, through all the tests (`course_supplied`).

**Two cases.**  Let two cases have no acceptable answer in common, though each has one.  Within any allowance of at
least one test they are told apart under supply iff some record that can still be reached supplies the outlet in both
and joins some two points in only one (`pair_settleable_iff`); so one test does it if any number do.  A look counts here
only if the outlet is supplied at the start in both cases.  Looks and complete settings are not enough: two cases can be
told apart by shutting one valve and leaving the others as they were, though they join the same points at the start and
under every complete setting (`Limits.CompleteSettings.settled_by_one_valve`).

Let a valve join the source directly to the outlet.  Two cases without a common acceptable answer in which the other
valves stand alike at every record that can still be reached are not told apart by any safe strategy
(`not_settleable_across`): when the outlet is supplied without the valve, its ends are joined already.

**More cases.**  For every family and allowance, a part of a settleable family that is split by none of the remaining
tests safe throughout the part has a common acceptable answer (`SettleableUnderSupply.mem_mentionSome`).  Suppose the
starting positions of the valves that answer and have not been commanded are known: each such valve starts alike in all
cases where it answers.  Then looks and commands to some of the valves settle nothing within an allowance that complete
settings do not settle within it (`settleable_iff_of_known`).  If also the type of answers is nonempty and there are at
most `n + 1` cases, the condition on nonempty parts is sufficient within `n` tests (`settleable_iff_of_known_of_card`).
This includes the situation where all valves have been commanded.  Without known positions the condition is not
sufficient, even if every valve answers and the outlet is supplied at the start in every case: of two parallel valves
each can be tested only by commanding the other, whose starting position is then lost, and no number of tests settles
which of the two were open (`Limits.CompleteSettings.parts_not_sufficient`).

If any valves may be stuck, commands that lead from the start to the record `(T, B)` are certain to supply the outlet
there iff the valves open at the start, without those of `T` shut in `B`, do so (`supplied_if_any_stuck_iff`, for any
monotone condition).

**Valves that may stick at any operation.**  Each command, to one valve, is obeyed or leaves that valve as it was
(`Operated`).  Both results here take the positions of all valves at the start as known and the outlet as supplied then;
after each command it is read only which points are joined.  There may be infinitely many valves.  Along the commands
and readings of any course, each command was certain to leave the outlet supplied, given the readings before it, iff the
valves open at the start that no command shuts supply the outlet by themselves (`supplied_if_any_may_stick_iff`).  So
with these readings the supply cannot be moved with certainty to a route that was not open at the start, however the
commands are chosen from the readings.  This fails if the position of the valve just operated can be seen
(`Ring.moved_if_position_seen`).

If no valve moves, whatever is commanded, the readings never change.  Some commands, one of them to move the valve `e`
from its position at the start, are each certain to keep the supply along this course and leave it certain at the end
that `e` is where it was, iff the outlet is supplied without `e` and the ends of `e` are not joined without it
(`found_if_any_may_stick_iff`).

**A ring main** (`Ring`).  The source `0` feeds the outlet `2` through `1` and, by a branch that may be shut, through
`3`.  Let first all valves answer, and let only the starting position of the branch valve `2` be unknown, with the main
open and the valve `3` shut.  The outlet is supplied at the start, and within any allowance of at least one test it can
be settled under supply whether `0` and `3` were then joined iff the valve `2` has not been commanded
(`found_iff_not_commanded`).

In the next results the branch valve `2` is out of reach, the main is open at the start, the valve `3` is shut, and the
valve `1` answers unless it is said to be stuck.  They hold for all the tests above, whichever valves have been
commanded; complete settings suffice for the positive ones.  Whether the valve `2` is open can be settled by one test,
also if `0` or `3` may be stuck (`branch_settleable`).  Let the valve `3` answer.  Whether the valve `0` is stuck open
can be settled by one test if `2` is open (`main_settleable`), and not at all if `2` is shut (`main_not_settleable`); so
the first answer decides whether there is a safe test for the second question, and two tests settle the second question
or report that `2` is shut (`main_or_branch_settleable`).  If the valve `1` is stuck open, it cannot be settled whether
`0` is stuck, even where both this and that `2` is open are known (`main_not_settleable_of_one_stuck`); so neither can
it where `1` may be stuck (`SettleableUnderSupply.mono`).

Let the valve `1` answer again and the valve `3` possibly be stuck shut.  Even with `2` known to be open, no test that
is safe in all the cases separates any two of them (`inseparable_of_stuck`), so that it cannot even be settled whether
the valve `0` is stuck or else reported that the valve `3` is (`main_or_stuck_not_settleable`).  This is for readings
of which points are joined; it says nothing about readings of a valve's position.

Now let the valves `0` and `1` be open at the start and answer, and `2` and `3` be shut.  If `2` and `3` may have been
stuck before but do not stick later, each can be tested under supply by a complete setting that shuts the other, and the
supply can then be moved to the branch iff both answer (`change_after_tests`).

Let only `1` and `2` possibly be open.  Whether there is a route from `0` to `3` now answers the same question after `0`
alone is opened, and after `3` alone, but not after both are, when it also matters whether `1` is open
(`separate_not_joint`).  Here the two operations are performed together and one question is asked afterwards.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.ValveRoutes

open SimpleGraph (fromEdgeSet fromEdgeSet_mono reachable_fromEdgeSet_eq_reflTransGen_toRel)
open _root_.Inquiry.Resolution
open Settling Settling.Remedies
open BoundedDisturbance (Tree)

variable {V E : Type} {ends : E → Sym2 V} {A A' B : Set E} {a b u v w : V}

/-- Open valves of `A` lead from `u` to `v`. -/
abbrev Route (ends : E → Sym2 V) (A : Set E) (u v : V) : Prop := (fromEdgeSet (ends '' A)).Reachable u v

theorem Route.mono (h : A ⊆ A') (hr : Route ends A u v) : Route ends A' u v :=
  SimpleGraph.Reachable.mono (fromEdgeSet_mono (Set.image_mono h)) hr

theorem route_monotone : Monotone fun A : Set E => Route ends A u v := fun _ _ h hr => Route.mono h hr

theorem route_of_mem {e : E} (he : e ∈ A) (h : ends e = s(u, v)) : Route ends A u v := by
  rw [Route, reachable_fromEdgeSet_eq_reflTransGen_toRel]
  exact .single ⟨e, he, h⟩

theorem Route.mem {W : Set V} (h : Route ends A u v)
    (hW : ∀ e ∈ A, ∀ x y, ends e = s(x, y) → x ∈ W → y ∈ W) (hu : u ∈ W) : v ∈ W := by
  rw [Route, reachable_fromEdgeSet_eq_reflTransGen_toRel] at h
  induction h with
  | refl => exact hu
  | tail _ hbc ih =>
    obtain ⟨e, he, hp⟩ := hbc
    exact hW e he _ _ hp ih

theorem Route.of_joined (h : ∀ e ∈ A, ∀ x y, ends e = s(x, y) → Route ends A' x y) (hr : Route ends A u v) :
    Route ends A' u v :=
  Route.mem (W := {w | Route ends A' u w}) hr (fun e he x y hxy hx => hx.trans (h e he x y hxy)) (.refl _)

/-! ## Routes after an operation -/

theorem route_insert_iff {e : E} (he : ends e = s(a, b)) :
    Route ends (insert e A) u v ↔ Route ends A u v ∨ (Route ends A u a ∧ Route ends A b v) ∨
      (Route ends A u b ∧ Route ends A a v) := by
  constructor
  · intro h
    refine Route.mem (W := {w | Route ends A u w ∨ (Route ends A u a ∧ Route ends A b w) ∨
      (Route ends A u b ∧ Route ends A a w)}) h ?_ (.inl (.refl _))
    rintro f (rfl | hf) x y hxy hx
    · rcases Sym2.eq_iff.1 (he.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [.inr (.inl ⟨h, .refl _⟩), .inr (.inl ⟨h, .refl _⟩), .inl h, .inr (.inr ⟨h, .refl _⟩), .inl h,
        .inr (.inr ⟨h, .refl _⟩)]
    · have hs := route_of_mem hf hxy
      exact hx.imp (·.trans hs) (Or.imp (And.imp_right (·.trans hs)) (And.imp_right (·.trans hs)))
  · have hm {x y : V} (h : Route ends A x y) : Route ends (insert e A) x y := Route.mono (Set.subset_insert _ _) h
    have he : Route ends (insert e A) a b := route_of_mem (Set.mem_insert _ _) he
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hm h
    · exact ((hm h).trans he).trans (hm h')
    · exact ((hm h).trans he.symm).trans (hm h')

private theorem route_union_of_joined {S : Set V} (hB : ∀ e ∈ B, ∀ x ∈ ends e, x ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, Route ends A x y → Route ends A' x y) (hu : u ∈ S) (hv : v ∈ S)
    (hr : Route ends (A ∪ B) u v) : Route ends (A' ∪ B) u v := by
  have hm {x y : V} (h : Route ends A' x y) : Route ends (A' ∪ B) x y := Route.mono Set.subset_union_left h
  obtain ⟨m, hmS, h1, h2⟩ := Route.mem (W := {w | ∃ m ∈ S, Route ends (A' ∪ B) u m ∧ Route ends A m w}) hr (by
    rintro e (he | he) x y hxy ⟨m, hmS, h1, h2⟩
    · exact ⟨m, hmS, h1, h2.trans (route_of_mem he hxy)⟩
    · have hx : x ∈ S := hB e he x (by simp [hxy])
      have hy : y ∈ S := hB e he y (by simp [hxy])
      exact ⟨y, hy, (h1.trans (hm (h m hmS x hx h2))).trans (route_of_mem (.inr he) hxy), .refl _⟩)
    ⟨u, hu, .refl _, .refl _⟩
  exact h1.trans (hm (h m hmS v hv h2))

theorem route_union_congr_iff {S : Set V} :
    (∀ B, (∀ e ∈ B, ∀ x ∈ ends e, x ∈ S) → ∀ u ∈ S, ∀ v ∈ S,
      (Route ends (A ∪ B) u v ↔ Route ends (A' ∪ B) u v)) ↔
      ∀ a ∈ S, ∀ b ∈ S, (Route ends A a b ↔ Route ends A' a b) :=
  ⟨fun h a ha b hb => by simpa using h ∅ (by simp) a ha b hb, fun h _ hB _ hu _ hv =>
    ⟨route_union_of_joined hB (fun x hx y hy => (h x hx y hy).1) hu hv,
      route_union_of_joined hB (fun x hx y hy => (h x hx y hy).2) hu hv⟩⟩

theorem route_union_congr_pair_iff {S : Set V} (hu : u ∈ S) (hv : v ∈ S)
    (hE : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ e, ends e = s(a, b)) :
    (∀ B, (∀ e ∈ B, ∀ x ∈ ends e, x ∈ S) → (Route ends (A ∪ B) u v ↔ Route ends (A' ∪ B) u v)) ↔
      Route ends A u v ∧ Route ends A' u v ∨ ¬ Route ends A u v ∧ ¬ Route ends A' u v ∧
        ∀ a ∈ S, ∀ b ∈ S, (Route ends A a b ↔ Route ends A' a b) := by
  constructor
  · intro h
    have h0 : Route ends A u v ↔ Route ends A' u v := by simpa using h ∅ (by simp)
    by_cases hA : Route ends A u v
    · exact .inl ⟨hA, h0.1 hA⟩
    have key {C C' : Set E}
        (h : ∀ B, (∀ e ∈ B, ∀ x ∈ ends e, x ∈ S) → Route ends (C ∪ B) u v → Route ends (C' ∪ B) u v)
        (hC : ¬ Route ends C' u v) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hr : Route ends C a b) :
        Route ends C' a b := by
      by_contra hn
      -- join `u` to `x` and `y` to `v`
      have step {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hr : Route ends C x y) (hn : ¬ Route ends C' x y) :
          Route ends C' u y ∨ Route ends C' x v := by
        by_contra! hno
        have hBr {p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpq : ∀ e, ends e = s(p, q) →
            ends e = s(u, x) ∨ ends e = s(y, v)) :
            Route ends (C ∪ {e | ends e = s(u, x) ∨ ends e = s(y, v)}) p q := by
          by_cases e : p = q
          · exact e ▸ .refl _
          · obtain ⟨e, he⟩ := hE p hp q hq e
            exact route_of_mem (.inr (hpq e he)) he
        have hr' := h {e | ends e = s(u, x) ∨ ends e = s(y, v)} (by
          rintro e (he | he) z hz <;> rw [he, Sym2.mem_iff] at hz <;> rcases hz with rfl | rfl <;> assumption)
          (((hBr hu hx fun _ => .inl).trans (Route.mono Set.subset_union_left hr)).trans (hBr hy hv fun _ => .inr))
        rcases Route.mem (W := {w | Route ends C' u w ∨ Route ends C' x w}) hr' (by
          rintro e (he | he | he) p q hpq hp
          · exact hp.imp (·.trans (route_of_mem he hpq)) (·.trans (route_of_mem he hpq))
          · rcases Sym2.eq_iff.1 (he.symm.trans hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [.inr (.refl _), .inl (.refl _)]
          · rcases Sym2.eq_iff.1 (he.symm.trans hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with hp | hp
            exacts [(hno.1 hp).elim, (hn hp).elim, (hC hp).elim, (hno.2 hp).elim]) (.inl (.refl _)) with h | h
        exacts [hC h, hno.2 h]
      rcases step ha hb hr hn with h1 | h1 <;> rcases step hb ha hr.symm (fun h => hn h.symm) with h2 | h2
      · exact hn (h2.symm.trans h1)
      · exact hC (h1.trans h2)
      · exact hC (h2.trans h1)
      · exact hn (h1.trans h2.symm)
    exact .inr ⟨hA, mt h0.2 hA, fun a ha b hb => ⟨key (fun B hB => (h B hB).1) (mt h0.2 hA) ha hb,
      key (fun B hB => (h B hB).2) hA ha hb⟩⟩
  · rintro (⟨h, h'⟩ | ⟨-, -, h⟩) B hB
    · exact iff_of_true (Route.mono Set.subset_union_left h) (Route.mono Set.subset_union_left h')
    · exact route_union_congr_iff.2 h B hB u hu v hv

namespace Limits.FewValves

/-- Valve `true` joins `2` and `3`, and valve `false` joins `0` and `1`. -/
def two (e : Bool) : Sym2 (Fin 4) := if e then s(2, 3) else s(0, 1)

theorem same_answers :
    (∀ B, Route two ({true} ∪ B) 0 1 ↔ Route two (∅ ∪ B) 0 1) ∧ ¬ Route two {true} 0 1 ∧
      Route two {true} 2 3 ∧ ¬ Route two ∅ 2 3 := by
  have key {C : Set Bool} (hC : false ∉ C) : ¬ Route two C 0 1 := fun h => by
    have := Route.mem (W := {0}) h (by
      rintro (_ | _) he x y hxy rfl
      · exact (hC he).elim
      · simp [two] at hxy) rfl
    simp at this
  refine ⟨fun B => ⟨fun h => ?_, Route.mono (Set.union_subset_union_left _ (Set.empty_subset _))⟩, key (by simp),
    route_of_mem rfl rfl, fun h => ?_⟩
  · have : false ∈ B := by
      by_contra hB
      exact key (by simpa using hB) h
    exact route_of_mem (.inr this) rfl
  · have := Route.mem (W := {2}) h (fun e he => he.elim) rfl
    simp at this

end Limits.FewValves

/-! ## Records of commands -/

/-- The valves open in the case `x` at the record `r`.  The first part of `x` is the valves open at the start and the
second the valves that do not answer commands; the first part of `r` is the valves commanded so far, and those of them
in the second part were last commanded open and the others shut. -/
def after (r x : Set E × Set E) : Set E := r.2 ∩ (r.1 \ x.2) ∪ x.1 \ (r.1 \ x.2)

variable {s d : V} {r r₀ x x' : Set E × Set E} {T T' : Set E}

theorem after_after (h : r₀.1 ⊆ r.1) : after r (after r₀ x, x.2) = after r x := by
  ext e
  have := @h e
  simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  tauto

theorem before_settled_stuck_known {Q : Set E → Prop} (T : Set E) (x : Set E × Set E)
    (h : ∀ x', x'.2 = x.2 → (∀ r, T ⊆ r.1 → after r x' = after r x) → (Q x'.1 ↔ Q x.1)) :
    Q (after (T, ∅) x) ∨ ¬ Q (after (T, Set.univ) x) := by
  by_cases hx : Q x.1
  · exact .inl ((h (after (T, ∅) x, x.2) rfl fun _ hr => after_after hr).2 hx)
  · exact .inr fun h' => hx ((h (after (T, Set.univ) x, x.2) rfl fun _ hr => after_after hr).1 h')

theorem before_settled_tfae {Q : Set E → Prop} (hQ : Monotone Q) (T : Set E) (x : Set E × Set E) : List.TFAE [
    ∀ x', (∀ r, T ⊆ r.1 → after r x' = after r x) → (Q x'.1 ↔ Q x.1),
    ∀ x', (Q (after (T, ∅) x') ↔ Q (after (T, ∅) x)) → (Q (after (T, Set.univ) x') ↔ Q (after (T, Set.univ) x)) →
      (Q x'.1 ↔ Q x.1),
    Q (after (T, ∅) x) ∨ ¬ Q (after (T, Set.univ) x)] := by
  tfae_have 1 → 3 := fun h => before_settled_stuck_known T x fun x' _ => h x'
  tfae_have 3 → 2 := by
    have low (x : Set E × Set E) : after (T, ∅) x ⊆ x.1 := by
      rintro e (h | h)
      exacts [h.1.elim, h.1]
    have up (x : Set E × Set E) : x.1 ⊆ after (T, Set.univ) x := fun e he => by
      by_cases h : e ∈ T \ x.2
      exacts [.inl ⟨trivial, h⟩, .inr ⟨he, h⟩]
    rintro (h | h) x' h0 h1
    · exact iff_of_true (hQ (low x') (h0.2 h)) (hQ (low x) h)
    · exact iff_of_false (fun hq => h (h1.1 (hQ (up x') hq))) fun hq => h (hQ (up x) hq)
  tfae_have 2 → 1 := fun h x' hx' =>
    h x' (by rw [hx' _ subset_rfl]) (by rw [hx' _ subset_rfl])
  tfae_finish

theorem supplied_if_any_stuck_iff {Q : Set E → Prop} (hQ : Monotone Q) :
    (∀ J, Q (after r (A, J))) ↔ Q (A \ (r.1 \ r.2)) := by
  constructor
  · refine fun h => hQ (fun e he => ?_) (h Aᶜ)
    simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff] at he ⊢
    tauto
  · refine fun h J => hQ (fun e he => ?_) h
    simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at he ⊢
    tauto

/-- The valves open when, in the case `x`, valves are commanded one at a time: `(e, B)` commands the valve `e` alone to
its position in `B`. -/
def opened (x : Set E × Set E) (l : List (E × Set E)) : Set E :=
  l.foldl (fun A c => after ({c.1}, c.2) (A, x.2)) x.1

theorem after_opened {l : List (E × Set E)} (h : ∀ c ∈ l, c.1 ∈ r.1) (x : Set E × Set E) :
    after r (opened x l, x.2) = after r x := by
  obtain ⟨A, J⟩ := x
  induction l generalizing A with
  | nil => rfl
  | cons c l ih =>
    exact (ih (fun c hc => h c (by simp [hc])) (after ({c.1}, c.2) (A, J))).trans
      (after_after (x := (A, J)) (Set.singleton_subset_iff.2 (h c (by simp))))

private theorem opened_append (x : Set E × Set E) (l l' : List (E × Set E)) :
    opened x (l ++ l') = opened (opened x l, x.2) l' := List.foldl_append

theorem exists_record (l : List (E × Set E)) :
    ∃ r : Set E × Set E, (∀ e, e ∈ r.1 ↔ ∃ B, (e, B) ∈ l) ∧ ∀ x, opened x l = after r x := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact ⟨(∅, ∅), by simp, fun x => by simp [opened, after]⟩
  | append_singleton l c ih =>
    obtain ⟨r, h1, h2⟩ := ih
    refine ⟨(insert c.1 r.1, {e | (e = c.1 ∧ e ∈ c.2) ∨ (e ≠ c.1 ∧ e ∈ r.2)}), fun e => ?_, fun x => ?_⟩
    · obtain ⟨f, B⟩ := c
      simp only [Set.mem_insert_iff, h1, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨B', h⟩)
        exacts [⟨B, .inr ⟨rfl, rfl⟩⟩, ⟨B', .inl h⟩]
      · rintro ⟨B', h | h⟩
        exacts [.inr ⟨B', h⟩, .inl h.1]
    · rw [opened_append, h2]
      ext e
      simp only [opened, List.foldl_cons, List.foldl_nil, after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
      tauto

theorem opened_map (B : Set E) (x : Set E × Set E) (l : List E) :
    opened x (l.map fun e => (e, B)) = after ({e | e ∈ l}, B) x := by
  obtain ⟨A, J⟩ := x
  induction l generalizing A with
  | nil => simp [opened, after]
  | cons c l ih =>
    refine (ih (after ({c}, B) (A, J))).trans ?_
    ext e
    simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      List.mem_cons]
    tauto

/-! ## Keeping an outlet supplied -/

theorem protected_order {l : List E} (hl : ∀ e, e ∈ l ↔ e ∈ r.1) (hp : l.Pairwise fun e f => f ∈ r.2 → e ∈ r.2)
    {Q : Set E → Prop} (hQ : Monotone Q) (h : Q x.1) (h' : Q (after r x)) (k : ℕ) :
    Q (opened x ((l.map fun e => (e, r.2)).take k)) := by
  rw [← List.map_take, opened_map]
  by_cases hB : ∀ e ∈ l.take k, e ∈ r.2
  · refine hQ (fun e he => ?_) h
    by_cases hc : e ∈ l.take k ∧ e ∉ x.2
    exacts [.inl ⟨hB e hc.1, hc⟩, .inr ⟨he, hc⟩]
  · push Not at hB
    obtain ⟨g, hg, hgB⟩ := hB
    refine hQ ?_ h'
    rintro e (⟨hb, hc⟩ | ⟨ha, hc⟩)
    · refine .inl ⟨hb, ?_, hc.2⟩
      by_contra hn
      have he := (hl e).2 hc.1
      rw [← List.take_append_drop k l] at hp he
      exact hgB ((List.pairwise_append.1 hp).2.2 g hg e ((List.mem_append.1 he).resolve_left hn) hb)
    · exact .inr ⟨ha, fun hc' => hc ⟨(hl e).1 (List.mem_of_mem_take hc'.1), hc'.2⟩⟩

theorem exists_order [Finite E] : ∃ order : Set E × Set E → List E, (∀ r e, e ∈ order r ↔ e ∈ r.1) ∧
    ∀ r, (order r).Pairwise fun e f => f ∈ r.2 → e ∈ r.2 := by
  have key (C : Set E) : ∃ l : List E, ∀ e, e ∈ l ↔ e ∈ C := ⟨(Set.toFinite C).toFinset.toList, by simp⟩
  choose l hl using key
  refine ⟨fun r => l (r.1 ∩ r.2) ++ l (r.1 \ r.2), fun r e => ?_, fun r => List.pairwise_append.2
    ⟨List.pairwise_iff_forall_sublist.2 fun h _ => ((hl _ _).1 (h.subset (by simp))).2,
      List.pairwise_iff_forall_sublist.2 fun h hf => (((hl _ _).1 (h.subset (by simp))).2 hf).elim,
      fun e he _ _ _ => ((hl _ e).1 he).2⟩⟩
  simp only [List.mem_append, hl, Set.mem_inter_iff, Set.mem_sdiff]
  tauto

/-- The test `i` brings the installation to the record `i.1` and reads whether two points are then joined. -/
def joined (ends : E → Sym2 V) (i : (Set E × Set E) × V × V) (x : Set E × Set E) : Prop :=
  Route ends (after i.1 x) i.2.1 i.2.2

/-- The tests that remain when the valves of `q.1` have been commanded and that supply `d` from `s` at their record in
every case of `q.2`. -/
def accessible (ends : E → Sym2 V) (s d : V) (q : Set E × Set (Set E × Set E)) : Set ((Set E × Set E) × V × V) :=
  {i | q.1 ⊆ i.1.1 ∧ ∀ x ∈ q.2, Route ends (after i.1 x) s d}

/-- When the valves of `T` have been commanded, `Γ` is settleable within `n` further tests, each of which supplies `d`
from `s` at its record in every case then live. -/
def SettleableUnderSupply {Y : Type} (R : Set E × Set E → Y → Prop) (ends : E → Sym2 V) (s d : V) (T : Set E) (n : ℕ)
    (Γ : Set (Set E × Set E)) : Prop :=
  SettleableFrom R (joined ends) (accessible ends s d) (fun q i o => (i.1.1, cell (joined ends) q.2 i o)) (T, Γ) n Γ

variable {Y : Type} {R : Set E × Set E → Y → Prop} {n : ℕ} {Γ Δ : Set (Set E × Set E)}

theorem SettleableUnderSupply.mono (hT : T ⊆ T') (hΔ : Δ ⊆ Γ) :
    SettleableUnderSupply R ends s d T' n Γ → SettleableUnderSupply R ends s d T n Δ :=
  fun ⟨σ, hw, hs⟩ => ⟨σ, Tree.WithinFrom.mono (Q := (Set E × Set (Set E × Set E))ᵒᵈ) (acc := accessible ends s d)
    (next := fun q i o => (i.1.1, cell (joined ends) q.2 i o))
    (fun q q' (h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2) _ hi => ⟨h.1.trans hi.1, fun x hx => hi.2 x (h.2 hx)⟩)
    (fun i o q q' (h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2) =>
      show i.1.1 ⊆ i.1.1 ∧ cell (joined ends) q'.2 i o ⊆ cell (joined ends) q.2 i o from
        ⟨subset_rfl, fun _ hx => ⟨h.2 hx.1, hx.2⟩⟩)
    (show T ⊆ T' ∧ Δ ⊆ Γ from ⟨hT, hΔ⟩) hw, settles_mono R _ σ hΔ hs⟩

theorem SettleableUnderSupply.mem_mentionSome (h : SettleableUnderSupply R ends s d T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (joined ends) (accessible ends s d (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  obtain ⟨σ, hw, hσ⟩ := h
  induction σ generalizing T Γ n with
  | done y => exact ⟨y, fun z hz => hσ z (hΔ hz)⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hi : i ∈ accessible ends s d (T, Δ) := ⟨hw.1.1, fun z hz => hw.1.2 z (hΔ hz)⟩
      obtain ⟨o, ho⟩ : ∃ o, ∀ z ∈ Δ, joined ends i z = o := by
        obtain rfl | ⟨x, hx⟩ := Δ.eq_empty_or_nonempty
        exacts [⟨True, fun _ h => h.elim⟩, ⟨_, fun z hz => hs i hi z hz x hx⟩]
      exact ih o (Γ := cell (joined ends) Γ i o) (fun z hz => ⟨hΔ hz, ho z hz⟩)
        (fun j hj => hs j ⟨hw.1.1.trans hj.1, hj.2⟩) (hw.2 _) (hσ _)

theorem course_supplied {order : Set E × Set E → List E} {σ : Tree ((Set E × Set E) × V × V) Prop Y}
    (ho : ∀ i ∈ σ.path (fun x i => joined ends i x) x,
      (∀ e, e ∈ order i.1 ↔ e ∈ i.1.1) ∧ (order i.1).Pairwise fun e f => f ∈ i.1.2 → e ∈ i.1.2)
    (hw : σ.WithinFrom (accessible ends s d) (fun q i o => (i.1.1, cell (joined ends) q.2 i o)) (T, Γ) n)
    (hx : x ∈ Γ) (hr : r.1 ⊆ T) (h : Route ends (after r x) s d) (m : ℕ) :
    Route ends (opened (after r x, x.2)
      (((σ.path (fun x i => joined ends i x) x).flatMap fun i => (order i.1).map fun e => (e, i.1.2)).take m)) s d := by
  induction σ generalizing T Γ n r m with
  | done y => simpa [Tree.path, opened] using h
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hi := after_after (x := x) (hr.trans hw.1.1)
      have hs := hw.1.2 x hx
      rw [Tree.path, List.forall_mem_cons] at ho
      obtain ⟨⟨ho, hp⟩, ho'⟩ := ho
      rw [Tree.path, List.flatMap_cons, List.take_append]
      rcases le_total m ((order i.1).map fun e => (e, i.1.2)).length with hm | hm
      · rw [Nat.sub_eq_zero_of_le hm, List.take_zero, List.append_nil]
        exact protected_order ho hp (x := (after r x, x.2)) route_monotone h (by rwa [hi]) m
      · have e : {e | e ∈ order i.1} = i.1.1 := Set.ext ho
        rw [List.take_of_length_le hm, opened_append, opened_map, e, hi]
        exact ih _ ho' (hw.2 _) ⟨hx, rfl⟩ subset_rfl hs _

/-! ## Two cases -/

theorem pair_settleable_iff (hx : ∃ y, R x y) (hx' : ∃ y, R x' y) (hR : {x, x'} ∉ mentionSome R) :
    SettleableUnderSupply R ends s d T (n + 1) {x, x'} ↔
      ∃ r p q, T ⊆ r.1 ∧ Route ends (after r x) s d ∧ Route ends (after r x') s d ∧
        ¬ (Route ends (after r x) p q ↔ Route ends (after r x') p q) := by
  constructor
  · intro h
    by_contra! hn
    refine hR (h.mem_mentionSome subset_rfl fun i hi => ?_)
    have e : joined ends i x = joined ends i x' :=
      propext (hn i.1 i.2.1 i.2.2 hi.1 (hi.2 x (.inl rfl)) (hi.2 x' (.inr rfl)))
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [rfl, e, e.symm, rfl]
  · rintro ⟨r, p, q, hT, h1, h2, hne⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', hy'⟩ := hx'
    classical
    refine ⟨.ask (r, p, q) fun o => .done (if joined ends (r, p, q) x = o then y else y'),
      ⟨⟨hT, by rintro _ (rfl | rfl); exacts [h1, h2]⟩, fun _ => trivial⟩, ?_⟩
    rintro o _ ⟨rfl | rfl, h⟩
    · simpa [h] using hy
    · have : joined ends (r, p, q) x ≠ o := fun ho => hne (iff_of_eq (ho.trans h.symm))
      simpa [this] using hy'

namespace Limits.CompleteSettings

/-- The valves `0` and `1` both join `0` and `1`, and the valve `2` joins the source `0` to the outlet `2`. -/
def three : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(0, 1), s(0, 2)]

theorem settled_by_one_valve :
    let x : Set (Fin 3) × Set (Fin 3) := ({0, 2}, ∅)
    let x' : Set (Fin 3) × Set (Fin 3) := ({1, 2}, ∅)
    Route three x.1 0 2 ∧ Route three x'.1 0 2 ∧
      SettleableUnderSupply (fun x (y : Prop) => y ↔ 0 ∈ x.1) three 0 2 ∅ 1 {x, x'} ∧
        ∀ r, r.1 = ∅ ∨ r.1 = Set.univ → ∀ p q, (Route three (after r x) p q ↔ Route three (after r x') p q) := by
  intro x x'
  have h2 {A : Set (Fin 3)} (h : 2 ∈ A) : Route three A 0 2 := route_of_mem h rfl
  have h1 : ¬ Route three (after ({0}, ∅) x) 0 1 := fun h => by
    have := Route.mem (W := {0, 2}) h (by
      intro e he p q hpq hp
      fin_cases e
      · simp [after, x] at he
      · simp [after, x] at he
      · rcases Sym2.eq_iff.1 (show s((0 : Fin 3), 2) = s(p, q) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      (by simp)
    simp at this
  have h1' : Route three (after ({0}, ∅) x') 0 1 := route_of_mem (e := 1) (by simp [after, x']) rfl
  refine ⟨h2 (by simp [x]), h2 (by simp [x']), ⟨.ask (({0}, ∅), 0, 1) fun o => .done ¬ o,
    ⟨⟨Set.empty_subset _, ?_⟩, fun _ => trivial⟩, ?_⟩, ?_⟩
  · rintro _ (rfl | rfl)
    exacts [h2 (by simp [after, x]), h2 (by simp [after, x'])]
  · rintro o _ ⟨rfl | rfl, rfl⟩
    · exact iff_of_true h1 (by simp [x])
    · exact iff_of_false (not_not.2 h1') (by simp [x'])
  · rintro ⟨T, B⟩ (h | h) p q <;> obtain rfl : T = _ := h
    · have : three '' x.1 = three '' x'.1 := by simp [x, x', Set.image_insert_eq, three]
      simp only [after, Set.empty_sdiff, Set.inter_empty, Set.empty_union, Set.sdiff_empty, Route, this]
    · simp [after, x, x']

private theorem route_three (C : Set (Fin 3)) : Route three C 0 1 ↔ 0 ∈ C ∨ 1 ∈ C := by
  constructor
  · intro h
    by_contra! hn
    have := Route.mem (W := {0, 2}) h (by
      intro e he p q hpq hp
      fin_cases e
      · exact (hn.1 he).elim
      · exact (hn.2 he).elim
      · rcases Sym2.eq_iff.1 (show s((0 : Fin 3), 2) = s(p, q) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      (by simp)
    simp at this
  · rintro (h | h)
    exacts [route_of_mem h rfl, route_of_mem h rfl]

private theorem image_three {C D : Set (Fin 3)} (hD : 0 ∈ D ∨ 1 ∈ D) (h : 2 ∈ C → 2 ∈ D) :
    three '' C ⊆ three '' D := by
  rintro _ ⟨e, he, rfl⟩
  fin_cases e
  · exact hD.elim (fun h => ⟨0, h, rfl⟩) fun h => ⟨1, h, rfl⟩
  · exact hD.elim (fun h => ⟨0, h, rfl⟩) fun h => ⟨1, h, rfl⟩
  · exact ⟨2, h he, rfl⟩

theorem parts_not_sufficient :
    let Γ : Set (Set (Fin 3) × Set (Fin 3)) := {({0, 1, 2}, ∅), ({0, 2}, ∅), ({1, 2}, ∅)}
    (∀ x ∈ Γ, Route three x.1 0 2) ∧
      (∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable (joined three) (accessible three 0 2 (∅, Δ)) Δ → Δ ∈ mentionSome Eq) ∧
        ∀ n, ¬ SettleableUnderSupply Eq three 0 2 ∅ n Γ := by
  intro Γ
  refine ⟨?_, ?_, fun n => ?_⟩
  · rintro _ (rfl | rfl | rfl) <;> exact route_of_mem (e := 2) (by simp) rfl
  · rintro Δ hΔ ⟨z, hz⟩ hs
    have t (j : Fin 3) (hj : j ≠ 2) := hs ((({j}, ∅) : Set (Fin 3) × Set (Fin 3)), 0, 1)
      ⟨Set.empty_subset _, fun x hx =>
        route_of_mem (e := 2) (by rcases hΔ hx with rfl | rfl | rfl <;> simp [after, hj.symm]) rfl⟩
    have t0 := t 0 (by decide)
    have t1 := t 1 (by decide)
    simp only [joined, route_three] at t0 t1
    refine ⟨z, fun x hx => ?_⟩
    have h0 := t0 x hx z hz
    have h1 := t1 x hx z hz
    rcases hΔ hx with rfl | rfl | rfl <;> rcases hΔ hz with rfl | rfl | rfl <;>
      first | rfl | (simp [after] at h0; done) | simp [after] at h1
  · -- once the valve `j` is commanded, two cases that differ only in it stand alike
    have same {A : Set (Fin 3)} {r : Set (Fin 3) × Set (Fin 3)} (j : Fin 3) (hj : j ∈ r.1)
        (hA : ∀ e ≠ j, e ∈ A ↔ e ∈ ({0, 1, 2} : Set (Fin 3))) : after r ({0, 1, 2}, ∅) = after r (A, ∅) := by
      ext e
      by_cases he : e = j
      · subst he
        simp [after, hj]
      · simp only [after, Set.mem_union, Set.mem_sdiff, hA e he]
    have lost {T : Set (Fin 3)} {n : ℕ} {Δ : Set (Set (Fin 3) × Set (Fin 3))} {A : Set (Fin 3)} (j : Fin 3)
        (hj : j ∈ T) (hA : ∀ e ≠ j, e ∈ A ↔ e ∈ ({0, 1, 2} : Set (Fin 3))) (hjA : j ∉ A)
        (h : SettleableUnderSupply Eq three 0 2 T n Δ) (hx : ({0, 1, 2}, ∅) ∈ Δ) (hx' : (A, ∅) ∈ Δ) : False := by
      obtain ⟨y, hy⟩ := h.mem_mentionSome (Δ := {({0, 1, 2}, ∅), (A, ∅)})
        (by rintro _ (rfl | rfl) <;> assumption) fun i hi => by
          have e : joined three i ({0, 1, 2}, ∅) = joined three i (A, ∅) := by
            simp only [joined, same j (hi.1 hj) hA]
          rintro _ (rfl | rfl) _ (rfl | rfl)
          exacts [rfl, e, e.symm, rfl]
      have : ({0, 1, 2} : Set (Fin 3)) = A := congrArg Prod.fst ((hy _ (.inl rfl)).trans (hy _ (.inr rfl)).symm)
      exact hjA (this ▸ (by fin_cases j <;> simp : j ∈ ({0, 1, 2} : Set (Fin 3))))
    rintro ⟨σ, hw, hs⟩
    generalize (∅ : Set (Fin 3)) = T at hw
    induction σ generalizing T n with
    | done y =>
      have := congrArg Prod.fst ((hs _ (.inl rfl)).trans (hs _ (.inr (.inl rfl))).symm)
      have := (Set.ext_iff.1 this 1).1 (by simp)
      simp at this
    | ask i k ih =>
      cases n with
      | zero => exact hw
      | succ n =>
        have sub := (⟨k _, hw.2 _, hs _⟩ : SettleableUnderSupply Eq three 0 2 i.1.1 n
          (cell (joined three) Γ i (joined three i ({0, 1, 2}, ∅))))
        have d0 : ∀ e ≠ (0 : Fin 3), e ∈ ({1, 2} : Set (Fin 3)) ↔ e ∈ ({0, 1, 2} : Set (Fin 3)) := by simp_all
        have d1 : ∀ e ≠ (1 : Fin 3), e ∈ ({0, 2} : Set (Fin 3)) ↔ e ∈ ({0, 1, 2} : Set (Fin 3)) := by simp_all
        by_cases h0 : 0 ∈ i.1.1
        · exact lost 0 h0 d0 (by simp) sub ⟨.inl rfl, rfl⟩ ⟨.inr (.inr rfl), by simp only [joined, same 0 h0 d0]⟩
        by_cases h1 : 1 ∈ i.1.1
        · exact lost 1 h1 d1 (by simp) sub ⟨.inl rfl, rfl⟩ ⟨.inr (.inl rfl), by simp only [joined, same 1 h1 d1]⟩
        have hΓ : cell (joined three) Γ i (joined three i ({0, 1, 2}, ∅)) = Γ := by
          refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, ?_⟩
          have : three '' after i.1 x = three '' after i.1 ({0, 1, 2}, ∅) := by
            refine (image_three ?_ ?_).antisymm (image_three ?_ ?_) <;> rcases hx with rfl | rfl | rfl <;>
              simp [after, h0, h1]
          simp only [joined, Route, this]
        have hw' := hw.2 (joined three i ({0, 1, 2}, ∅))
        have hs' : settles Eq (joined three) _ (cell (joined three) Γ i (joined three i ({0, 1, 2}, ∅))) := hs _
        rw [hΓ] at hs'
        exact ih _ _ hs' i.1.1 (by simpa only [hΓ] using hw')

end Limits.CompleteSettings

theorem route_insert_across {e : E} (he : ends e = s(s, d)) (h : Route ends A s d) :
    Route ends (insert e A) u v ↔ Route ends A u v := by
  rw [route_insert_iff he]
  refine or_iff_left_of_imp ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact (h1.trans h).trans h2
  · exact (h1.trans h.symm).trans h2

theorem not_settleable_across {e : E} (he : ends e = s(s, d))
    (hxx' : ∀ r, T ⊆ r.1 → after r x \ {e} = after r x' \ {e}) (hR : {x, x'} ∉ mentionSome R) (n : ℕ) :
    ¬ SettleableUnderSupply R ends s d T n {x, x'} := by
  intro h
  refine hR (h.mem_mentionSome subset_rfl fun i hi => ?_)
  have key {C D : Set E} (hCD : C \ {e} = D \ {e}) (hD : Route ends D s d) (p q : V) (hr : Route ends C p q) :
      Route ends D p q := by
    refine (route_insert_across he hD).1 (Route.mono (fun z hz => ?_) hr)
    by_cases hze : z = e
    · exact .inl hze
    · exact .inr (hCD.subset ⟨hz, hze⟩).1
  have e₀ : joined ends i x = joined ends i x' := propext ⟨key (hxx' i.1 hi.1) (hi.2 x' (.inr rfl)) _ _,
    key (hxx' i.1 hi.1).symm (hi.2 x (.inl rfl)) _ _⟩
  rintro _ (rfl | rfl) _ (rfl | rfl)
  exacts [rfl, e₀, e₀.symm, rfl]

/-! ## Known starting positions -/

private theorem after_eq_of_known (hA : ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A)) (hr : T ⊆ r.1) :
    after r x = after (Set.univ, r.2 ∩ r.1 ∪ A \ r.1) x := by
  ext e
  have h1 := hA e
  have h2 := @hr e
  simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and]
  tauto

theorem settleable_iff_of_known (hA : ∀ x ∈ Γ, ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A)) :
    SettleableUnderSupply R ends s d T n Γ ↔ SettleableUnderSupply R ends s d Set.univ n Γ := by
  refine ⟨?_, .mono (Set.subset_univ _) subset_rfl⟩
  rintro ⟨σ, hw, hs⟩
  induction σ generalizing T Γ n with
  | done y => exact ⟨.done y, trivial, hs⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have e (x) (hx : x ∈ Γ) := after_eq_of_known (hA x hx) hw.1.1
      obtain ⟨k', hk⟩ := (settlesFrom_ask_iff (R := R) (t := joined ends) (Γ := Γ) (n := n)
        (next := fun q i o => (i.1.1, cell (joined ends) q.2 i o))).2 ⟨(show
          ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2) ∈
        accessible ends s d (Set.univ, Γ) from ⟨subset_rfl, fun x hx => e x hx ▸ hw.1.2 x hx⟩), fun o => by
          have hc : cell (joined ends) Γ ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2) o = cell (joined ends) Γ i o := by
            ext x
            refine and_congr_right fun hx => ?_
            simp only [joined, e x hx]
          rw [hc]
          exact ih o (Γ := cell (joined ends) Γ i o) (fun x hx f hf hfi => hA x hx.1 f hf fun h => hfi (hw.1.1 h))
            (hw.2 o) (hs o)⟩
      exact ⟨_, hk⟩

theorem settleable_iff_of_known_of_card [Nonempty Y] (hA : ∀ x ∈ Γ, ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A))
    (hn : Γ.encard ≤ n + 1) :
    SettleableUnderSupply R ends s d T n Γ ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable (joined ends) (accessible ends s d (T, Δ)) Δ → Δ ∈ mentionSome R := by
  refine ⟨fun h Δ hΔ _ hs => h.mem_mentionSome hΔ hs, fun h => ?_⟩
  obtain ⟨σ, hw, hs⟩ := (settleableFrom_cell_iff (t := joined ends) (acc := fun K => accessible ends s d (Set.univ, K))
    (fun _ _ h _ hi => ⟨hi.1, fun x hx => hi.2 x (h hx)⟩) (.inl hn)).2 fun Δ hΔ hne hs => h Δ hΔ hne
      fun i hi x hx x' hx' => by
        have e (x) (hx : x ∈ Δ) := after_eq_of_known (hA x (hΔ hx)) hi.1
        have := hs ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2)
          ⟨subset_rfl, fun x hx => e x hx ▸ hi.2 x hx⟩ x hx x' hx'
        simpa only [joined, e x hx, e x' hx'] using this
  refine SettleableUnderSupply.mono (Set.subset_univ _) subset_rfl ⟨σ, ?_, hs⟩
  clear hs h hA hn
  induction σ generalizing Γ n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n => exact ⟨hw.1, fun o => by simpa only [Set.univ_subset_iff.1 hw.1.1] using ih o (hw.2 o)⟩

/-! ## Valves that may stick at any operation -/

/-- `A'` can be the open valves after the command `i`, which opens a valve (`true`) or shuts it (`false`), when `A` were
open before: the valve commanded obeys or stays as it was, and no other valve moves. -/
def Operated (i : E × Bool) (A A' : Set E) : Prop :=
  ∀ f, (f ∈ A → f ∈ A' ∨ i = (f, false)) ∧ (f ∈ A' → f ∈ A ∨ i = (f, true))

/-- `S 0, …, S n` can be the successive sets of open valves under the first `n` commands of `op`. -/
def Obeys (op : ℕ → E × Bool) (n : ℕ) (S : ℕ → Set E) : Prop := ∀ k < n, Operated (op k) (S k) (S (k + 1))

/-- The valves of `A` that none of the first `n` commands shuts. -/
def standing (op : ℕ → E × Bool) (n : ℕ) (A : Set E) : Set E := {e ∈ A | ∀ k < n, op k ≠ (e, false)}

variable {op : ℕ → E × Bool} {S : ℕ → Set E} {N : ℕ}

theorem Obeys.standing_subset {n : ℕ} (h : Obeys op n S) : standing op n (S 0) ⊆ S n := by
  rintro e ⟨h₀, he⟩
  have key : ∀ k ≤ n, e ∈ S k := by
    intro k hk
    induction k with
    | zero => exact h₀
    | succ k ih => exact ((h k hk e).1 (ih (by omega))).resolve_right (he k hk)
  exact key n le_rfl

private theorem Route.exists_finite (h : Route ends A u v) : ∃ F ⊆ A, F.Finite ∧ Route ends F u v :=
  Route.mem (W := {w | ∃ F ⊆ A, F.Finite ∧ Route ends F u w}) h (fun e he _ _ hxy ⟨F, hF, hf, hr⟩ =>
    ⟨insert e F, Set.insert_subset he hF, hf.insert e, (Route.mono (Set.subset_insert _ _) hr).trans
      (route_of_mem (Set.mem_insert _ _) hxy)⟩) ⟨∅, Set.empty_subset _, Set.finite_empty, .refl _⟩

theorem supplied_if_any_may_stick_iff (hS : Obeys op N S) (h₀ : Route ends (S 0) s d) :
    (∀ n < N, ∀ S', Obeys op (n + 1) S' → S' 0 = S 0 →
      (∀ k ≤ n, ∀ p q, Route ends (S' k) p q ↔ Route ends (S k) p q) → Route ends (S' (n + 1)) s d) ↔
      Route ends (standing op N (S 0)) s d := by
  constructor
  · intro hsafe
    -- a course with the same readings in which every route from `s` to `d` keeps to valves open since the start
    have shadow : ∀ n ≤ N, ∃ S', Obeys op n S' ∧ S' 0 = S 0 ∧
        (∀ k ≤ n, S' k ⊆ S k ∧ ∀ p q, Route ends (S' k) p q ↔ Route ends (S k) p q) ∧ Route ends (S' n) s d ∧
          ∀ D ⊆ S' n, Route ends D s d → Route ends (D ∩ standing op n (S 0)) s d := by
      intro n hn
      induction n with
      | zero =>
        exact ⟨S, fun k hk => by omega, rfl, fun k _ => ⟨subset_rfl, fun _ _ => Iff.rfl⟩, h₀,
          fun D hD hr => Route.mono (fun e he => ⟨he, hD he, fun k hk => by omega⟩) hr⟩
      | succ n ih =>
        obtain ⟨S', h1, h2, h3, h4, h5⟩ := ih (by omega)
        -- the valve commanded is shut if it is to be shut, and stays as it was if it is to be opened
        obtain ⟨C, hC⟩ : ∃ C, C = {f ∈ S' n | op n ≠ (f, false)} := ⟨_, rfl⟩
        have hCr : Route ends C s d := by
          have := hsafe n (by omega) (fun k => if k ≤ n then S' k else C) (fun k hk f => ?_) (by simpa using h2)
            fun k hk => by simpa [hk] using (h3 k hk).2
          · simpa using this
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            · simpa only [ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)] using h1 k hk f
            · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, hC, Set.mem_ofPred_eq]
              tauto
        have hCI : ∀ D ⊆ C, Route ends D s d → Route ends (D ∩ standing op (n + 1) (S 0)) s d := by
          intro D hD hr
          have hsub : D ∩ standing op n (S 0) ⊆ D ∩ standing op (n + 1) (S 0) := by
            rintro f ⟨hf, hf0, hfn⟩
            refine ⟨hf, hf0, fun k hk => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            · exact hfn k hk
            · have := hD hf
              rw [hC] at this
              exact this.2
          exact Route.mono hsub (h5 D (hD.trans (hC ▸ Set.sep_subset _ _)) hr)
        have hCS : C ⊆ S (n + 1) := by
          intro f hf
          rw [hC] at hf
          exact ((hS n (by omega) f).1 ((h3 n le_rfl).1 hf.1)).resolve_right hf.2
        -- of the valves really open, add as many as leave each route from `s` to `d` its standing part
        obtain ⟨T, -, ⟨hT1, hT2, hT3⟩, hmax⟩ := zorn_subset_nonempty {T | C ⊆ T ∧ T ⊆ S (n + 1) ∧
          ∀ D ⊆ T, Route ends D s d → Route ends (D ∩ standing op (n + 1) (S 0)) s d} (fun c hc hchain hne => by
            refine ⟨⋃₀ c, ⟨?_, Set.sUnion_subset fun T hT => (hc hT).2.1, fun D hD hr => ?_⟩,
              fun T hT => Set.subset_sUnion_of_mem hT⟩
            · obtain ⟨T, hT⟩ := hne
              exact (hc hT).1.trans (Set.subset_sUnion_of_mem hT)
            · obtain ⟨F, hF, hf, hr⟩ := hr.exists_finite
              obtain ⟨T, hT, hFT⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
                hchain.directedOn hf (hF.trans hD)
              exact Route.mono (Set.inter_subset_inter_left _ hF) ((hc hT).2.2 F hFT hr))
          C ⟨subset_rfl, hCS, hCI⟩
        have hTr := Route.mono hT1 hCr
        have hj : ∀ f ∈ S (n + 1), ∀ x y, ends f = s(x, y) → Route ends T x y := by
          intro f hf x y hxy
          by_contra hn
          have hm : insert f T ⊆ T := by
            refine hmax ⟨hT1.trans (Set.subset_insert _ _), Set.insert_subset hf hT2, fun D hD hr => ?_⟩
              (Set.subset_insert _ _)
            have hD' : D \ {f} ⊆ T := fun z hz => (hD hz.1).resolve_left hz.2
            have hr' : Route ends (insert f (D \ {f})) s d := Route.mono (by simp) hr
            rcases (route_insert_iff hxy).1 hr' with h | ⟨h, h'⟩ | ⟨h, h'⟩
            · exact Route.mono (Set.inter_subset_inter_left _ Set.sdiff_subset) (hT3 _ hD' h)
            · exact (hn ((Route.mono hD' h).symm.trans (hTr.trans (Route.mono hD' h').symm))).elim
            · exact (hn ((Route.mono hD' h').trans (hTr.symm.trans (Route.mono hD' h)))).elim
          exact hn (route_of_mem (hm (Set.mem_insert _ _)) hxy)
        refine ⟨fun k => if k ≤ n then S' k ∪ {f ∈ T | ∀ j, k ≤ j → j ≤ n + 1 → f ∈ S j} else T, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk f
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · simp only [ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)]
            constructor
            · rintro (hf | ⟨hf, hj⟩)
              · exact ((h1 k hk f).1 hf).imp_left .inl
              · exact .inl (.inr ⟨hf, fun j hj1 => hj j (by omega)⟩)
            · rintro (hf | ⟨hf, hj⟩)
              · exact ((h1 k hk f).2 hf).imp_left .inl
              · refine ((hS k (by omega) f).2 (hj (k + 1) le_rfl (by omega))).imp_left fun hk' =>
                  .inr ⟨hf, fun j hj1 hj2 => ?_⟩
                rcases hj1.eq_or_lt with rfl | h
                · exact hk'
                · exact hj j h hj2
          · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
            constructor
            · rintro (hf | ⟨hf, -⟩)
              · by_cases h : op k = (f, false)
                · exact .inr h
                · exact .inl (hT1 (hC ▸ ⟨hf, h⟩))
              · exact .inl hf
            · intro hf
              refine ((hS k (by omega) f).2 (hT2 hf)).imp_left fun hn => .inr ⟨hf, fun j hj1 hj2 => ?_⟩
              obtain rfl | rfl : j = k ∨ j = k + 1 := by omega
              · exact hn
              · exact hT2 hf
        · beta_reduce
          rw [ite_eq_left (Nat.zero_le n), h2]
          exact Set.union_eq_left.2 fun f hf => hf.2 0 le_rfl (Nat.zero_le _)
        · intro k hk
          by_cases hkn : k ≤ n
          · simp only [ite_eq_left hkn]
            have sub := Set.union_subset (h3 k hkn).1
              fun f (hf : f ∈ {f ∈ T | ∀ j, k ≤ j → j ≤ n + 1 → f ∈ S j}) => hf.2 k le_rfl hk
            exact ⟨sub, fun p q => ⟨Route.mono sub, fun hr =>
              Route.mono Set.subset_union_left (((h3 k hkn).2 p q).2 hr)⟩⟩
          · obtain rfl : k = n + 1 := by omega
            simp only [ite_eq_right hkn]
            exact ⟨hT2, fun p q => ⟨Route.mono hT2, Route.of_joined hj⟩⟩
        · simpa using hTr
        · simpa using hT3
    obtain ⟨S', -, -, -, h4, h5⟩ := shadow N le_rfl
    exact Route.mono Set.inter_subset_right (h5 _ subset_rfl h4)
  · intro h n hn S' hS' h0 _
    have hsub : standing op N (S 0) ⊆ standing op (n + 1) (S' 0) := by
      rintro e ⟨he, hk⟩
      exact ⟨h0 ▸ he, fun k hkn => hk k (by omega)⟩
    exact Route.mono (hsub.trans hS'.standing_subset) h

theorem found_if_any_may_stick_iff (h₀ : Route ends A s d) {e : E} (he : ends e = s(a, b)) :
    (∃ op n, (∃ k < n, ∃ c, op k = (e, c) ∧ (c = true ↔ e ∉ A)) ∧
      (∀ m < n, ∀ S, Obeys op (m + 1) S → S 0 = A →
        (∀ k ≤ m, ∀ p q, Route ends (S k) p q ↔ Route ends A p q) → Route ends (S (m + 1)) s d) ∧
      ∀ S, Obeys op n S → S 0 = A → (∀ k ≤ n, ∀ p q, Route ends (S k) p q ↔ Route ends A p q) →
        (e ∈ S n ↔ e ∈ A)) ↔ Route ends (A \ {e}) s d ∧ ¬ Route ends (A \ {e}) a b := by
  constructor
  · rintro ⟨op, n, ⟨k, hk, c, hop, hc⟩, hsafe, hknown⟩
    constructor
    · refine Route.mono ?_ ((supplied_if_any_may_stick_iff (S := fun _ => A) (fun _ _ _ => ⟨.inl, .inl⟩) h₀).1 hsafe)
      rintro f ⟨hf, hfk⟩
      refine ⟨hf, ?_⟩
      rintro rfl
      have hc' : c = false := by simpa [hf] using hc
      exact hfk k hk (hc' ▸ hop)
    · intro hab
      -- whether `e` moves then or not, the same points are joined
      have same {F : Set E} (h1 : A \ {e} ⊆ F) (h2 : F ⊆ insert e A) (p q : V) :
          Route ends F p q ↔ Route ends (A \ {e}) p q := by
        refine ⟨Route.of_joined fun f hf x y hxy => ?_, Route.mono h1⟩
        by_cases hfe : f = e
        · rcases Sym2.eq_iff.1 (he.symm.trans (hfe ▸ hxy)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hab, hab.symm]
        · exact route_of_mem ⟨(h2 hf).resolve_left hfe, hfe⟩ hxy
      have hAF := same (F := A) Set.sdiff_subset (Set.subset_insert _ _)
      obtain ⟨F, hF, heF⟩ : ∃ F, (∀ f, f ≠ e → (f ∈ F ↔ f ∈ A)) ∧ (e ∈ F ↔ e ∉ A) := by
        by_cases heA : e ∈ A
        · exact ⟨A \ {e}, fun f hf => by simp [hf], by simp [heA]⟩
        · exact ⟨insert e A, fun f hf => by simp [hf], by simp [heA]⟩
      have hFj := same (F := F) (fun f hf => (hF f hf.2).2 hf.1) fun f hf => by
        by_cases hfe : f = e
        exacts [.inl hfe, .inr ((hF f hfe).1 hf)]
      have := hknown (fun j => if j ≤ k then A else F) (fun j hj f => ?_) (by simp) fun j _ p q => by
        split_ifs
        exacts [Iff.rfl, (hFj p q).trans (hAF p q).symm]
      · simp only [ite_eq_right (not_le.2 hk), heF] at this
        tauto
      · beta_reduce
        rcases lt_trichotomy j k with h | rfl | h
        · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
          exact ⟨.inl, .inl⟩
        · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), hop]
          by_cases hfe : f = e
          · subst hfe
            by_cases hf : f ∈ A <;> cases c <;> simp_all
          · exact ⟨fun h => .inl ((hF f hfe).2 h), fun h => .inl ((hF f hfe).1 h)⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact ⟨.inl, .inl⟩
  · rintro ⟨hs, hab⟩
    obtain ⟨c, hc⟩ : ∃ c : Bool, c = true ↔ e ∉ A := by
      by_cases h : e ∈ A
      exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
    have sub {S : ℕ → Set E} (hS : Obeys (fun _ => (e, c)) 1 S) (h0 : S 0 = A) {f : E} (hf : f ≠ e) :
        f ∈ S 1 ↔ f ∈ A := by
      have := hS 0 one_pos f
      simp only [h0, Prod.mk.injEq, hf.symm, false_and, or_false, zero_add] at this
      exact ⟨this.2, this.1⟩
    refine ⟨fun _ => (e, c), 1, ⟨0, one_pos, c, rfl, hc⟩, fun m hm S hS h0 _ => ?_, fun S hS h0 hj => ?_⟩
    · obtain rfl : m = 0 := by omega
      exact Route.mono (fun f (hf : f ∈ A \ {e}) => (sub hS h0 hf.2).2 hf.1) hs
    · by_contra hne
      by_cases heA : e ∈ A
      · have heS : e ∉ S 1 := fun h => hne (iff_of_true h heA)
        refine hab (Route.mono (fun f hf => ?_) ((hj 1 le_rfl a b).2 (route_of_mem heA he)))
        have hfe : f ≠ e := fun h => heS (h ▸ hf)
        exact ⟨(sub hS h0 hfe).1 hf, hfe⟩
      · have heS : e ∈ S 1 := by_contra fun h => hne (iff_of_false h heA)
        exact hab (Route.mono (fun f hf => ⟨hf, fun h => heA (h ▸ hf)⟩) ((hj 1 le_rfl a b).1 (route_of_mem heS he)))

/-! ## A ring main -/

namespace Ring

/-- Valve `0` joins the source `0` to `1`, valve `1` joins `1` to the outlet `2`, valve `2` joins the source to `3`, and
valve `3` joins `3` to the outlet. -/
def ring : Fin 4 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(0, 3), s(3, 2)]

/-- At the start the valves `0` and `1` are open and `3` is shut.  The branch valve `2` is out of reach, and open if `c`;
the valve `0` is stuck if `m`, and the valve `3` if `k`.  The valve `1` answers. -/
def case (c m k : Bool) : Set (Fin 4) × Set (Fin 4) :=
  ({e | e = 0 ∨ e = 1 ∨ e = 2 ∧ c = true}, {e | e = 2 ∨ e = 0 ∧ m = true ∨ e = 3 ∧ k = true})

/-- The points joined to the source when the valves `b` are open. -/
def reached (b : Fin 4 → Bool) : Fin 4 → Bool :=
  ![true, b 0 || (b 2 && b 3 && b 1), (b 0 && b 1) || (b 2 && b 3), b 2 || (b 0 && b 1 && b 3)]

theorem route_iff_reached (b : Fin 4 → Bool) (v : Fin 4) : Route ring {e | b e = true} 0 v ↔ reached b v = true := by
  constructor
  · have key : ∀ e x y, ring e = s(x, y) → ∀ b : Fin 4 → Bool, b e = true → reached b x = true → reached b y = true := by
      decide
    exact fun h => Route.mem (W := {w | reached b w = true}) h (fun e he x y hxy => key e x y hxy b he) rfl
  · have r0 (h : b 0 = true) : Route ring {e | b e = true} 0 1 := route_of_mem (e := 0) h rfl
    have r1 (h : b 1 = true) : Route ring {e | b e = true} 1 2 := route_of_mem (e := 1) h rfl
    have r2 (h : b 2 = true) : Route ring {e | b e = true} 0 3 := route_of_mem (e := 2) h rfl
    have r3 (h : b 3 = true) : Route ring {e | b e = true} 3 2 := route_of_mem (e := 3) h rfl
    intro h
    fin_cases v
    · exact .refl _
    · simp only [reached, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Bool.or_eq_true,
        Bool.and_eq_true] at h
      rcases h with h | ⟨⟨h2, h3⟩, h1⟩
      · exact r0 h
      · exact ((r2 h2).trans (r3 h3)).trans (r1 h1).symm
    · have h : (b 0 = true ∧ b 1 = true) ∨ (b 2 = true ∧ b 3 = true) := by simpa [reached] using h
      rcases h with ⟨h0, h1⟩ | ⟨h2, h3⟩
      · exact (r0 h0).trans (r1 h1)
      · exact (r2 h2).trans (r3 h3)
    · have h : b 2 = true ∨ ((b 0 = true ∧ b 1 = true) ∧ b 3 = true) := by simpa [reached] using h
      rcases h with h | ⟨⟨h0, h1⟩, h3⟩
      · exact r2 h
      · exact ((r0 h0).trans (r1 h1)).trans (r3 h3).symm

open Classical in
private theorem route_iff_reached_mem (C : Set (Fin 4)) (v : Fin 4) :
    Route ring C 0 v ↔ reached (fun e => decide (e ∈ C)) v = true := by
  rw [← route_iff_reached]
  simp

theorem separate_not_joint {A : Set (Fin 4)} (hA : A ⊆ {1, 2}) :
    (Route ring (A ∪ {0}) 0 3 ↔ Route ring A 0 3) ∧ (Route ring (A ∪ {3}) 0 3 ↔ Route ring A 0 3) ∧
      (Route ring (A ∪ {0, 3}) 0 3 ↔ Route ring A 0 3 ∨ 1 ∈ A) := by
  classical
  have h0 : (0 : Fin 4) ∉ A := fun h => by simpa using hA h
  have h3 : (3 : Fin 4) ∉ A := fun h => by simpa using hA h
  simp only [route_iff_reached_mem]
  simp [reached, h0, h3]

theorem moved_if_position_seen {S : ℕ → Set (Fin 4)}
    (hS : Obeys (fun k => if k = 0 then (3, true) else (0, false)) 2 S) (h₀ : S 0 = {0, 1, 2}) :
    Route ring (S 1) 0 2 ∧ (3 ∈ S 1 → Route ring (S 2) 0 2) ∧
      ¬ Route ring (standing (fun k => if k = 0 then (3, true) else (0, false)) 2 (S 0)) 0 2 := by
  classical
  have h1 : ({0, 1, 2} : Set (Fin 4)) ⊆ S 1 := fun f hf =>
    ((hS 0 (by omega) f).1 (h₀ ▸ hf)).resolve_right (by simp)
  have h2 {f : Fin 4} (hf : f ∈ S 1) (hf0 : f ≠ 0) : f ∈ S 2 :=
    ((hS 1 (by omega) f).1 hf).resolve_right (by simp [hf0.symm])
  refine ⟨Route.mono h1 ((route_iff_reached_mem _ _).2 (by simp [reached])), fun h3 => ?_, ?_⟩
  · have r2 : Route ring (S 2) 0 3 := route_of_mem (e := 2) (h2 (h1 (by simp)) (by decide)) rfl
    have r3 : Route ring (S 2) 3 2 := route_of_mem (e := 3) (h2 h3 (by decide)) rfl
    exact r2.trans r3
  · rw [route_iff_reached_mem]
    have : (0 : Fin 4) ∉ standing (fun k => if k = 0 then ((3 : Fin 4), true) else (0, false)) 2 (S 0) :=
      fun h => h.2 1 (by omega) rfl
    have h3 : (3 : Fin 4) ∉ standing (fun k => if k = 0 then ((3 : Fin 4), true) else (0, false)) 2 (S 0) :=
      fun h => by simpa [h₀] using h.1
    simp [reached, this, h3]

theorem change_after_tests {J : Set (Fin 4)} (hJ : J ⊆ {2, 3}) :
    Route ring (after (Set.univ, {0, 1, 3}) ({0, 1}, J)) 0 2 ∧
      (Route ring (after (Set.univ, {0, 1, 3}) ({0, 1}, J)) 0 3 ↔ 3 ∉ J) ∧
      Route ring (after (Set.univ, {0, 1, 2}) ({0, 1}, J)) 0 2 ∧
        (Route ring (after (Set.univ, {0, 1, 2}) ({0, 1}, J)) 0 3 ↔ 2 ∉ J) ∧
          (Route ring (after (Set.univ, {2, 3}) ({0, 1}, J)) 0 2 ↔ 2 ∉ J ∧ 3 ∉ J) := by
  classical
  have h0 : (0 : Fin 4) ∉ J := fun h => by simpa using hJ h
  have h1 : (1 : Fin 4) ∉ J := fun h => by simpa using hJ h
  simp only [route_iff_reached_mem]
  simp [reached, after, h0, h1]

variable {T : Set (Fin 4)}

private theorem after_congr {r : Set (Fin 4) × Set (Fin 4)} (h : 2 ∈ r.1) :
    after r ({0, 1}, ∅) = after r ({0, 1, 2}, ∅) := by
  ext e
  by_cases he : e = 2
  · subst he
    simp [after, h]
  · simp [after, he]

theorem found_iff_not_commanded (n : ℕ) :
    (∀ x ∈ ({({0, 1}, ∅), ({0, 1, 2}, ∅)} : Set (Set (Fin 4) × Set (Fin 4))), Route ring x.1 0 2) ∧
      (SettleableUnderSupply (fun x (y : Prop) => y ↔ Route ring x.1 0 3) ring 0 2 T (n + 1)
        {({0, 1}, ∅), ({0, 1, 2}, ∅)} ↔ 2 ∉ T) := by
  classical
  have h1 : ¬ Route ring {0, 1} 0 3 := by rw [route_iff_reached_mem]; simp [reached]
  have h2 : Route ring {0, 1, 2} 0 3 := by rw [route_iff_reached_mem]; simp [reached]
  refine ⟨?_, fun h hT => ?_, fun hT => ?_⟩
  · rintro _ (rfl | rfl) <;> rw [route_iff_reached_mem] <;> simp [reached]
  · obtain ⟨r, p, q, hr, -, -, hne⟩ := (pair_settleable_iff ⟨_, Iff.rfl⟩ ⟨_, Iff.rfl⟩ fun ⟨y, hy⟩ =>
      h1 ((hy _ (.inl rfl)).1 ((hy _ (.inr rfl)).2 h2))).1 h
    exact hne (by rw [after_congr (hr hT)])
  · refine ⟨.ask ((T, {0, 1}), 0, 3) fun o => .done o, ⟨⟨subset_rfl, ?_⟩, fun _ => trivial⟩, ?_⟩
    · rintro _ (rfl | rfl) <;> rw [route_iff_reached_mem] <;> simp [reached, after, em]
    · rintro o _ ⟨rfl | rfl, rfl⟩ <;> simp only [joined, route_iff_reached_mem] <;> simp [reached, after, hT]

open Classical in
theorem after_case (B : Set (Fin 4)) (c m k : Bool) :
    after (Set.univ, B) (case c m k) =
      {e | ![m || decide (0 ∈ B), decide (1 ∈ B), c, !k && decide (3 ∈ B)] e = true} := by
  ext e
  fin_cases e <;> cases m <;> cases k <;> simp [after, case]

private theorem known (c m k : Bool) :
    ∀ e ∉ (case c m k).2, e ∉ T → (e ∈ (case c m k).1 ↔ e ∈ ({0, 1} : Set (Fin 4))) := by
  intro e he _
  have : e ≠ 2 := fun h => he (.inl h)
  simp [case, this]

/-- Whether the branch is open. -/
def BranchOpen (x : Set (Fin 4) × Set (Fin 4)) (y : Prop) : Prop := y ↔ 2 ∈ x.1

/-- Whether the valve `0` is stuck. -/
def MainStuck (x : Set (Fin 4) × Set (Fin 4)) (y : Prop) : Prop := y ↔ 0 ∈ x.2

theorem mainStuck_iff (c m k : Bool) (y : Prop) : MainStuck (case c m k) y ↔ (y ↔ m = true) := by
  simp [MainStuck, case]

theorem branch_reading (c m k : Bool) :
    Route ring (after (Set.univ, {0, 1}) (case c m k)) 0 2 ∧
      (Route ring (after (Set.univ, {0, 1}) (case c m k)) 0 3 ↔ c = true) := by
  classical
  simp only [after_case, route_iff_reached]
  cases c <;> cases m <;> cases k <;> simp [reached]

theorem main_reading (m : Bool) :
    Route ring (after (Set.univ, {3}) (case true m false)) 0 2 ∧
      (Route ring (after (Set.univ, {3}) (case true m false)) 0 1 ↔ m = true) := by
  classical
  simp only [after_case, route_iff_reached]
  cases m <;> simp [reached]

theorem branch_settleable : SettleableUnderSupply BranchOpen ring 0 2 T 1 {x | ∃ c m k, x = case c m k} := by
  refine ⟨.ask ((Set.univ, {0, 1}), 0, 3) fun o => .done o, ⟨⟨Set.subset_univ _, ?_⟩, fun _ => trivial⟩, ?_⟩
  · rintro _ ⟨c, m, k, rfl⟩
    exact (branch_reading c m k).1
  · rintro o _ ⟨⟨c, m, k, rfl⟩, rfl⟩
    exact (branch_reading c m k).2.trans (by simp [case])

theorem main_settleable : SettleableUnderSupply MainStuck ring 0 2 T 1 {x | ∃ m, x = case true m false} := by
  refine ⟨.ask ((Set.univ, {3}), 0, 1) fun o => .done o, ⟨⟨Set.subset_univ _, ?_⟩, fun _ => trivial⟩, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact (main_reading m).1
  · rintro o _ ⟨⟨m, rfl⟩, rfl⟩
    exact (mainStuck_iff _ _ _ _).2 (main_reading m).2

theorem main_or_branch_settleable :
    SettleableUnderSupply (fun x (y : Option Prop) => y.elim (2 ∉ x.1) (MainStuck x)) ring 0 2 T 2
      {x | ∃ c m, x = case c m false} := by
  classical
  refine ⟨.ask ((Set.univ, {0, 1}), 0, 3) fun o =>
    if o then .ask ((Set.univ, {3}), 0, 1) fun o' => .done (some o') else .done none,
    ⟨⟨Set.subset_univ _, ?_⟩, fun o => ?_⟩, fun o => ?_⟩
  · rintro _ ⟨c, m, rfl⟩
    exact (branch_reading c m false).1
  · beta_reduce
    split_ifs with ho
    · refine ⟨⟨subset_rfl, ?_⟩, fun _ => trivial⟩
      rintro _ ⟨⟨c, m, rfl⟩, h⟩
      obtain rfl := (branch_reading c m false).2.1 ((iff_of_eq h).2 ho)
      exact (main_reading m).1
    · trivial
  · beta_reduce
    split_ifs with ho
    · rintro o' _ ⟨⟨⟨c, m, rfl⟩, h⟩, rfl⟩
      obtain rfl := (branch_reading c m false).2.1 ((iff_of_eq h).2 ho)
      exact (mainStuck_iff _ _ _ _).2 (main_reading m).2
    · rintro _ ⟨⟨c, m, rfl⟩, h⟩
      have := mt (branch_reading c m false).2.2 fun hj => ho ((iff_of_eq h).1 hj)
      simpa [case] using this

theorem main_not_settleable (n : ℕ) :
    ¬ SettleableUnderSupply MainStuck ring 0 2 T n {x | ∃ m, x = case false m false} := by
  classical
  intro h
  obtain ⟨y, hy⟩ := h.mem_mentionSome subset_rfl fun i hi => by
    have e (m : Bool) := after_eq_of_known (known (T := T) false m false) hi.1
    generalize i.1.2 ∩ i.1.1 ∪ {0, 1} \ i.1.1 = B at e
    -- without the branch the outlet is supplied only if the valve `0` is open even where it answers
    have h0 : (0 : Fin 4) ∈ B := by
      have := hi.2 _ ⟨false, rfl⟩
      rw [e, after_case, route_iff_reached] at this
      simp [reached] at this
      exact this.1
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    simp only [joined, e, after_case, h0, decide_true, Bool.or_true]
  have h1 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨true, rfl⟩)
  have h2 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨false, rfl⟩)
  simp_all

theorem main_not_settleable_of_one_stuck (n : ℕ) :
    ¬ SettleableUnderSupply MainStuck ring 0 2 T n
      {x | ∃ m, x = ((case true m false).1, insert 1 (case true m false).2)} := by
  classical
  intro h
  obtain ⟨y, hy⟩ := h.mem_mentionSome subset_rfl fun i hi => by
    obtain ⟨b, hb⟩ : ∃ b : Bool, b = true ↔ 3 ∈ i.1.1 ∧ 3 ∈ i.1.2 := ⟨decide _, decide_eq_true_iff⟩
    obtain ⟨a, ha⟩ : ∃ a : Bool, a = true ↔ 0 ∈ i.1.1 → 0 ∈ i.1.2 := ⟨decide _, decide_eq_true_iff⟩
    have e (m : Bool) : after i.1 ((case true m false).1, insert 1 (case true m false).2) =
        {e | ![m || a, true, true, b] e = true} := by
      ext e
      fin_cases e <;> cases m <;> simp [after, case, ha, hb] <;> tauto
    have hs := hi.2 _ ⟨false, rfl⟩
    rw [e, route_iff_reached] at hs
    -- the valve `0` is open even where it answers, or the valve `3` is open and all points are joined
    have all (hab : a = false) (m : Bool) (v : Fin 4) :
        Route ring (after i.1 ((case true m false).1, insert 1 (case true m false).2)) 0 v := by
      rw [e, route_iff_reached]
      have : b = true := by simpa [reached, hab] using hs
      fin_cases v <;> simp [reached, this]
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    cases hab : a with
    | true => simp only [joined, e, hab, Bool.or_true]
    | false => exact propext (iff_of_true ((all hab m _).symm.trans (all hab m _))
        ((all hab m' _).symm.trans (all hab m' _)))
  have h1 := hy _ ⟨true, rfl⟩
  have h2 := hy _ ⟨false, rfl⟩
  simp [MainStuck, case] at h1 h2
  exact h2 h1

theorem inseparable_of_stuck : Inseparable (joined ring) (accessible ring 0 2 (T, {x | ∃ m k, x = case true m k}))
    {x | ∃ m k, x = case true m k} := by
  classical
  intro i hi
  have e (m k : Bool) := after_eq_of_known (known (T := T) true m k) hi.1
  generalize i.1.2 ∩ i.1.1 ∪ {0, 1} \ i.1.1 = B at e
  -- valve `3` may be stuck shut, so both valves of the main are open, and every point is joined to the source
  have h01 : (0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B := by
    have := hi.2 _ ⟨false, true, rfl⟩
    rw [e, after_case, route_iff_reached] at this
    simpa [reached] using this
  have all (m k : Bool) (v : Fin 4) : Route ring (after i.1 (case true m k)) 0 v := by
    rw [e, after_case, route_iff_reached]
    fin_cases v <;> simp [reached, h01.1, h01.2]
  rintro _ ⟨m, k, rfl⟩ _ ⟨m', k', rfl⟩
  exact propext (iff_of_true ((all m k _).symm.trans (all m k _)) ((all m' k' _).symm.trans (all m' k' _)))

theorem main_or_stuck_not_settleable (n : ℕ) :
    ¬ SettleableUnderSupply (fun x (y : Option Prop) => y.elim (3 ∈ x.2) (MainStuck x)) ring 0 2 T n
      {x | ∃ m k, x = case true m k} := by
  intro h
  obtain ⟨_ | y, hy⟩ := h.mem_mentionSome subset_rfl inseparable_of_stuck
  · simpa [case] using hy _ ⟨false, false, rfl⟩
  · have h1 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨true, false, rfl⟩)
    have h2 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨false, false, rfl⟩)
    simp_all

end Ring

end Cascade.Inquiry.DisturbingTests.ValveRoutes
