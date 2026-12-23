import Cascade.Standin.Presence
import CascadeMemory.Ground.SharedGatedLinks

/-!
# A summary of a gated stand-in that does not list its worlds

Routes that are possible separately may need different worlds (`Combined.gated_support_not_feasible`), so a summary of a
gated part cannot record possible routes pair by pair.  A table can instead give each pair of slots a bit and constrain
the bits, together with the variables that describe the world, so that in every world the bit of a pair says whether a
route joins it there (`IsGatedTable`).  Such a table exists with size polynomial in the slots and the compiled gates
(`exists_gatedTable`).  Entries read under one assignment are read in one world, and for a stand-in whose worlds are
independent of its structure the tables of its upper and of its known edges give exactly the possible answers
(`gatedTable_possible`).  A table is built for one bound and gives no lengths.
-/

set_option autoImplicit false

namespace Cascade.Standin
open Prep Ground

variable {n ℓ : ℕ} {I : Input}

/-- The constraints `cs` can be satisfied over every world whose descriptions refer within their declared candidates,
and wherever they hold the bit `r a z` says whether a gated route of length `1..ℓ` leads from `a` to `z` in the world
of the assignment. -/
def IsGatedTable (I : Input) (es : List GEdge) (ℓ : ℕ) (cs : List G) (r : Fin n → Fin n → ℕ) : Prop :=
  (∀ W : World, (∀ d, W.ref d ∈ I.candOf d) → ∃ w, I.InDom w ∧ decode w = W ∧ ∀ g ∈ cs, g.eval w = true) ∧
  ∀ w, I.InDom w → (∀ g ∈ cs, g.eval w = true) → ∀ S T : List (Fin n),
    Ops.LinkQ (decode w) n ℓ S T es ↔ ∃ a ∈ S, ∃ z ∈ T, w (.aux (r a z)) ≠ 0

theorem exists_gatedTable (hc : I.org.H.acyclicCheck = true) (es : List GEdge) (ℓ : ℕ) :
    ∃ (cs : List G) (r : Fin n → Fin n → ℕ), IsGatedTable I es ℓ cs r ∧ (cs.map G.size).sum ≤
      (min ℓ n + 1) * n ^ 2 * (8 * (es.map fun e => (compile I [] [] e.gate.toFml).size).sum + 9) := by
  let f (e : GEdge) : Option (Fin n × Fin n × G) :=
    if h : e.src < n ∧ e.dst < n then some (⟨_, h.1⟩, ⟨_, h.2⟩, compile I [] [] e.gate.toFml) else none
  have hf {e x} : f e = some x ↔ e.src = x.1 ∧ e.dst = x.2.1 ∧ compile I [] [] e.gate.toFml = x.2.2 := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, g⟩ := x
    simp only [f]
    split_ifs with h
    · simp
    · simp only [false_iff]; rintro ⟨rfl, rfl, -⟩; exact h ⟨ha, hb⟩
  have hsize : ((es.filterMap f).map fun e => e.2.2.size).sum ≤
      (es.map fun e => (compile I [] [] e.gate.toFml).size).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.filterMap_cons]
      split
      · simp only [List.map_cons, List.sum_cons]; omega
      · rename_i x hx
        simp only [List.map_cons, List.sum_cons, (hf.1 hx).2.2]; omega
  obtain ⟨cs, r, hx, hr, hs⟩ := exists_linked_constraints (es.filterMap f) ℓ fun x hx u hu j => by
    obtain ⟨e, -, he⟩ := List.mem_filterMap.1 hx
    rintro rfl
    exact compile_vars I [] [] _ _ ((hf.1 he).2.2 ▸ hu)
  refine ⟨cs, r, ⟨fun W hW => ?_, fun w hw h S T => ?_⟩, hs.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · obtain ⟨w, hw, -, h⟩ := hx (encode W 0)
    refine ⟨w, fun d => ?_, ?_, h⟩
    · rw [hw _ (by simp)]; exact List.mem_map_of_mem (hW d)
    · rw [← decode_encode W 0]; simp [decode, hw]
  · simp only [hr w h]
    refine linkQ_iff_linked fun x y => ?_
    simp only [List.mem_filterMap, hf]
    constructor
    · rintro ⟨x, ⟨e, he, h1, h2, h3⟩, rfl, rfl, hg⟩
      rw [← h3, compile_correct I hc hw, Gate.fsem_toFml] at hg
      exact ⟨e, he, h1, h2, hg⟩
    · rintro ⟨e, he, h1, h2, hg⟩
      exact ⟨(x, y, _), ⟨e, he, h1, h2, rfl⟩, rfl, rfl, by rwa [compile_correct I hc hw, Gate.fsem_toFml]⟩

/-- `Adm` are the admissible worlds, whatever the completion. -/
theorem gatedTable_possible {p : Standin n} {csHi csLo : List G} {rHi rLo : Fin n → Fin n → ℕ}
    (hi : IsGatedTable I p.hiN ℓ csHi rHi) (lo : IsGatedTable I p.known ℓ csLo rLo) {Adm : World → Prop}
    (hA : ∀ W, Adm W → ∀ d, W.ref d ∈ I.candOf d) (hok : p.loOK = true) (S T : List (Fin n)) :
    ((∃ x ∈ familyWith p Adm, Ops.LinkQ x.2 n ℓ S T x.1.2) ↔ ∃ w, I.InDom w ∧ (∀ g ∈ csHi, g.eval w = true) ∧
      Adm (decode w) ∧ ∃ a ∈ S, ∃ z ∈ T, w (.aux (rHi a z)) ≠ 0) ∧
    ((∃ x ∈ familyWith p Adm, ¬ Ops.LinkQ x.2 n ℓ S T x.1.2) ↔ ∃ w, I.InDom w ∧ (∀ g ∈ csLo, g.eval w = true) ∧
      Adm (decode w) ∧ ∀ a ∈ S, ∀ z ∈ T, w (.aux (rLo a z)) = 0) := by
  constructor <;> constructor
  · rintro ⟨x, ⟨hx, hW⟩, hq⟩
    obtain ⟨w, hw, e, hcs⟩ := hi.1 _ (hA _ hW)
    exact ⟨w, hw, hcs, e ▸ hW, (hi.2 w hw hcs S T).1 (e ▸ linkQ_mono ((edges_family p _).1 ⟨_, hx⟩).2.2 hq)⟩
  · rintro ⟨w, hw, hcs, hW, h⟩
    exact ⟨((p.upSlots, p.hiN), decode w), ⟨top_mem p hok, hW⟩, (hi.2 w hw hcs S T).2 h⟩
  · rintro ⟨x, ⟨hx, hW⟩, hq⟩
    obtain ⟨w, hw, e, hcs⟩ := lo.1 _ (hA _ hW)
    refine ⟨w, hw, hcs, e ▸ hW, fun a ha z hz => by_contra fun h => hq ?_⟩
    exact linkQ_mono hx.2.2.1 (e ▸ (lo.2 w hw hcs S T).2 ⟨a, ha, z, hz, h⟩)
  · rintro ⟨w, hw, hcs, hW, h⟩
    refine ⟨((p.upSlots, p.known), decode w), ⟨mid_mem p hok, hW⟩, fun hq => ?_⟩
    obtain ⟨a, ha, z, hz, h'⟩ := (lo.2 w hw hcs S T).1 hq
    exact h' (h a ha z hz)

end Cascade.Standin
