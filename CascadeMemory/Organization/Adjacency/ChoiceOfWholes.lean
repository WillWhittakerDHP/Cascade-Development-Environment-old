import CascadeMemory.Organization.Adjacency.CommonWholes

/-!
# Adjacency and connection as co-membership, by the choice of wholes

One link graph supplies wholes in several ways.  With a whole for each link, co-membership of distinct participants is
adjacency; with a whole for each connected component, it is connection.  With any wholes that contain every link and
join only connected participants, adjacency implies co-membership, which implies connection, and the closure of
co-membership is connection.  In that sense the three are readings of one situation, and what converts them is which
sets count as wholes.

The links have to be supplied.  The chain and the triangle of `not_from_common_wholes_and_connection` both meet the last
condition with their one common whole, and differ in adjacency.  Which natural class of situations supplies enough to
recover the links, and by what feature, is not settled here.
-/

set_option autoImplicit false

namespace Cascade.Organization.Adjacency

open _root_.Organization.Incidence Relation

variable {M : Type} (G : SimpleGraph M)

theorem shareW_links_and_components :
    (∀ a b, a ≠ b → (ShareW (fun m (e : G.edgeSet) => m ∈ e.1) a b ↔ G.Adj a b)) ∧
      ∀ a b, ShareW (fun m (c : G.ConnectedComponent) => G.connectedComponentMk m = c) a b ↔ G.Reachable a b := by
  refine ⟨fun a b h => ⟨fun ⟨⟨e, he⟩, ha, hb⟩ => ?_, fun h => ⟨⟨s(a, b), h⟩, by simp, by simp⟩⟩, fun a b => ?_⟩
  · obtain rfl := (Sym2.mem_and_mem_iff h).1 ⟨ha, hb⟩
    exact he
  · simp [ShareW, eq_comm, SimpleGraph.ConnectedComponent.eq]

variable {G} in
theorem closure_shareW_iff {W : Type} {I : M → W → Prop} (hl : ∀ a b, G.Adj a b → ShareW I a b)
    (hc : ∀ a b, ShareW I a b → G.Reachable a b) {a b : M} : ReflTransGen (ShareW I) a b ↔ G.Reachable a b := by
  refine ⟨fun h => ?_, fun h => ReflTransGen.mono hl _ _ (G.reachable_iff_reflTransGen a b |>.1 h)⟩
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hc _ _ h)

end Cascade.Organization.Adjacency
