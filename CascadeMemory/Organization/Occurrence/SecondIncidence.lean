import Organization.Occurrence
import Organization.Perspectives

/-!
# Adjacency from a second incidence

Beside the membership `I` of members in wholes stands a second incidence `J` of joints in wholes.  Two wholes can then be
adjacent, by a common joint, while sharing no member and while nothing connects them: connection runs over shared members
and over the joints admitted as passable.  Admitting one more joint merges the classes of the wholes it meets and does
nothing else (`conn_insert_iff`).

Call two wholes in contact when they overlap or are adjacent in this way.  The same overlap and the same contact are then
compatible with a joining link and with none: a single joint between two wholes that share no member connects them if it is
passable (`conn_singleton_iff`) and not otherwise (`conn_empty_iff`).  So contact does not settle the link.

The occurrences `ends : O → W × W` are the joints with two ends, met as in `partInc`.  Their ordered ends add the side,
which participation does not carry (`sides_need_positions`); the adjacency they give is symmetric.  Reversing an
occurrence leaves membership, participation, connection and every symmetric distance between its ends as they were, so a
history warrants a side only if it keeps something that the reversal changes, such as the order in which a passage met the
two ends.

When bearers are classified under several perspectives, spaces and assemblies say, the cell organization has a cell for
each realized signature, and two spaces share a bearer exactly when some cell lies in both (`shareM_iff_cell`).  Such a
cell is itself the observation of a shared bearer, so the cell organization settles sharing only by containing it.
Knowing which pairs of a space and an assembly have a bearer in common does not settle it
(`inhabited_pairs_not_shareM`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SecondIncidence
open _root_.Organization.Occurrence _root_.Organization.Incidence Relation

variable {M O W : Type} {I : M → W → Prop} {J : O → W → Prop} {P : Set O}

/-- Adjacent and not overlapping: distinct wholes with a common joint and no common member.  A joint represents an
adjacency and does not warrant one: that it is a physical contact, or a separator, is a further premise.  A theory that
explains an adjacency by joints says what datum warrants the joint, such as an observed contact of that pair or a statement
of place, and on which class of situations the joint then determines the relation. -/
def SecondShared (I : M → W → Prop) (J : O → W → Prop) (v w : W) : Prop := v ≠ w ∧ ShareM J v w ∧ ¬ ShareM I v w

/-- Connection by shared members and by the joints in `P`, the passable ones.  With `P = Set.univ` every adjacency is a
connection; a smaller `P` admits joints one at a time.  A joint may meet any number of wholes, as a volume does
into which several spaces open; how much passes through it is not represented. -/
def Conn (I : M → W → Prop) (J : O → W → Prop) (P : Set O) : W → W → Prop :=
  ReflTransGen fun v w => ShareM I v w ∨ ∃ o ∈ P, J o v ∧ J o w

theorem secondShared_ends_iff (ends : O → W × W) (v w : W) :
    SecondShared I (fun o w => partInc ends w o) v w ↔
      v ≠ w ∧ (∃ o, ends o = (v, w) ∨ ends o = (w, v)) ∧ ¬ ShareM I v w :=
  and_congr_right fun h => and_congr_left fun _ => exists_congr fun o => by
    simp only [partInc, Prod.ext_iff]; grind

theorem conn_insert_iff (o : O) (x y : W) : Conn I J (insert o P) x y ↔
    Conn I J P x y ∨ ∃ v w, J o v ∧ J o w ∧ Conn I J P x v ∧ Conn I J P w y := by
  have mono {x y} (h : Conn I J P x y) : Conn I J (insert o P) x y :=
    ReflTransGen.mono (fun _ _ h => h.imp_right fun ⟨o', h, h'⟩ => ⟨o', .inr h, h'⟩) _ _ h
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | tail _ hs ih =>
      rcases hs with hs | ⟨o', rfl | ho, hs⟩
      · exact ih.imp (·.tail (.inl hs)) fun ⟨v, w, hv, hw, h, h'⟩ => ⟨v, w, hv, hw, h, h'.tail (.inl hs)⟩
      · exact .inr (ih.elim (fun h => ⟨_, _, hs.1, hs.2, h, .refl⟩) fun ⟨v, _, hv, _, h, _⟩ => ⟨v, _, hv, hs.2, h, .refl⟩)
      · exact ih.imp (·.tail (.inr ⟨o', ho, hs⟩))
          fun ⟨v, w, hv, hw, h, h'⟩ => ⟨v, w, hv, hw, h, h'.tail (.inr ⟨o', ho, hs⟩)⟩
  · rintro (h | ⟨v, w, hv, hw, h, h'⟩)
    · exact mono h
    · exact ((mono h).tail (.inr ⟨o, .inl rfl, hv, hw⟩)).trans (mono h')

theorem conn_empty_iff (hI : ∀ v w, ShareM I v w → v = w) {x y : W} : Conn I J ∅ x y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hI _ _ (h.resolve_right (by simp)))

theorem conn_singleton_iff (hI : ∀ v w, ShareM I v w → v = w) (o : O) {x y : W} :
    Conn I J {o} x y ↔ x = y ∨ J o x ∧ J o y := by
  rw [← insert_empty_eq, conn_insert_iff]
  simp only [conn_empty_iff hI]
  grind

/-- Three wholes in a row, no two of them connected: joints between `0` and `1` and between `1` and `2`, no member and
nothing passable. -/
theorem row_without_connection :
    let I : Empty → Fin 3 → Prop := fun _ _ => False
    let J : Bool → Fin 3 → Prop := fun o w => partInc (fun o => cond o (0, 1) (1, 2)) w o
    SecondShared I J 0 1 ∧ SecondShared I J 1 2 ∧ ¬ SecondShared I J 0 2 ∧ ∀ v w, Conn I J ∅ v w → v = w := by
  refine ⟨?_, ?_, ?_, fun v w => (conn_empty_iff (by simp [ShareM])).1⟩ <;>
    simp [secondShared_ends_iff, ShareM]

/-- One occurrence between two wholes.  Exchanging them preserves participation, and only the identity preserves the
ordered ends. -/
theorem sides_need_positions :
    let ends : Unit → Bool × Bool := fun _ => (false, true)
    (∀ w o, partInc ends (!w) o ↔ partInc ends w o) ∧
      ∀ (φ : Equiv.Perm Bool) (g : Equiv.Perm Unit), (∀ o, ends (g o) = Prod.map φ φ (ends o)) → φ = .refl _ := by
  refine ⟨by simp [partInc], fun φ g h => Equiv.ext fun b => ?_⟩
  have := h ()
  simp only [Prod.map, Prod.mk.injEq] at this
  cases b
  exacts [this.1.symm, this.2.symm]

/-- Coarsening the wholes along `f` carries every joint along, and an adjacency is lost just when its two wholes merge or
the wholes merged with them share a member. -/
theorem SecondShared.map_iff {W' : Type} (f : W → W') {v w : W} (h : SecondShared I J v w) :
    SecondShared (Relation.Map I id f) (Relation.Map J id f) (f v) (f w) ↔
      f v ≠ f w ∧ ∀ v' w', f v' = f v → f w' = f w → ¬ ShareM I v' w' := by
  obtain ⟨-, ⟨o, hv, hw⟩, -⟩ := h
  refine and_congr_right fun _ => ⟨fun h v' w' ev ew ⟨m, hv', hw'⟩ => h.2 ⟨m, ⟨m, v', hv', rfl, ev⟩, m, w', hw', rfl, ew⟩,
    fun h => ⟨⟨o, ⟨o, v, hv, rfl, rfl⟩, o, w, hw, rfl, rfl⟩, ?_⟩⟩
  rintro ⟨m, ⟨_, v', hv', rfl, ev⟩, _, w', hw', rfl, ew⟩
  exact h v' w' ev ew ⟨_, hv', hw'⟩

theorem partInc_map {W' : Type} (f : W → W') (ends : O → W × W) :
    (fun o w => partInc (Prod.map f f ∘ ends) w o) = Relation.Map (fun o w => partInc ends w o) id f := by
  funext o w
  simp [partInc, Relation.Map, or_and_right, exists_or]

theorem shareM_iff_cell {β P : Type} {Cl : P → Type} (cls : (p : P) → β → Cl p → Prop) {p : P} {v w : Cl p} :
    ShareM (cls p) v w ↔
      ((_root_.Organization.Perspectives.CellOrg cls).σ (.cls p v) ∩
        (_root_.Organization.Perspectives.CellOrg cls).σ (.cls p w)).Nonempty := by
  constructor
  · rintro ⟨b, hv, hw⟩
    exact ⟨.cell ⟨_, b, rfl⟩, ⟨_, hv, rfl⟩, _, hw, rfl⟩
  · rintro ⟨_, ⟨⟨_, b, rfl⟩, hv, rfl⟩, _, hw, h⟩
    cases h
    exact ⟨b, hv, hw⟩

/-- Two spaces and one assembly holding both boundary elements.  In each situation each space has an element in common
with the assembly, and only in the first do the spaces have one in common.  The realized signatures differ. -/
theorem inhabited_pairs_not_shareM : ∃ I I' : Bool → Bool → Prop,
    (∀ s, (fib I s).Nonempty) ∧ (∀ s, (fib I' s).Nonempty) ∧ ShareM I false true ∧ ¬ ShareM I' false true :=
  ⟨fun _ _ => True, Eq, fun _ => ⟨true, trivial⟩, fun s => ⟨s, rfl⟩, ⟨true, trivial, trivial⟩, by simp [ShareM]⟩

end Cascade.Organization.Occurrence.SecondIncidence
