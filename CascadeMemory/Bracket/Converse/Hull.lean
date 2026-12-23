import CascadeMemory.Bracket.Converse.ClassRelative

/-!
# The hull of a family in a class of questions

For a class `Q` of questions monotone along a reflexive `le`, the hull of a family `Γ` is the intersection of the members
of `Q` true throughout `Γ`.  If `Q` defines the up-set of `b`, then `b` decides "everywhere" for `Q` iff the hull is the
up-set of `b` (`bottom_exact_iff_hull_eq`).  The hull depends on `Q`: it is the up-set of `Γ` when that up-set is in `Q`
(`hull_iff_upOf`), as it is, for a transitive `le`, when `Q` holds all monotone questions.
-/

set_option autoImplicit false

namespace Cascade.Bracket.Converse

variable {M : Type*} {le : M → M → Prop} {Q : Set (M → Prop)} {Γ : Set M}

theorem bottom_exact_iff_hull_eq (hrefl : ∀ x, le x x) (hmono : ∀ q ∈ Q, Mono le q) {b : M}
    (hb : ∃ q ∈ Q, ∀ y, q y ↔ le b y) :
    (∀ q ∈ Q, (∀ m ∈ Γ, q m) ↔ q b) ↔ ∀ x, (∀ q ∈ Q, (∀ m ∈ Γ, q m) → q x) ↔ le b x := by
  obtain ⟨p, hp, hpb⟩ := hb
  constructor
  · exact fun h x => ⟨fun hx => (hpb x).1 (hx p hp ((h p hp).2 ((hpb b).2 (hrefl b)))),
      fun hx q hq hΓ => hmono q hq b x hx ((h q hq).1 hΓ)⟩
  · exact fun h q hq => ⟨(h b).2 (hrefl b) q hq,
      fun hqb m hm => hmono q hq b m ((h m).1 fun _ _ hΓ => hΓ m hm) hqb⟩

theorem hull_iff_upOf (hrefl : ∀ x, le x x) (hmono : ∀ q ∈ Q, Mono le q) (hΓ : upOf le Γ ∈ Q) (x : M) :
    (∀ q ∈ Q, (∀ m ∈ Γ, q m) → q x) ↔ upOf le Γ x :=
  ⟨fun h => h _ hΓ fun m hm => ⟨m, hm, hrefl m⟩, fun ⟨m, hm, hmx⟩ q hq h => hmono q hq m x hmx (h m hm)⟩

end Cascade.Bracket.Converse
