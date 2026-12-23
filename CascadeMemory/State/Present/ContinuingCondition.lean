import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility
import Cascade.Answer.Field

/-!
# When a condition reported at one stage holds of what continues at another

A point of `D` is a bearer at a stage, and `cont` is a supplied relation of continuity between such points.  A condition
persists when it is the same at points that `cont` relates.  Given that and nothing else, and a condition with at least
two values, a report at `x` settles the condition at `y` iff a chain of `cont`, in either direction, joins them
(`condition_carried_iff`).

On one history `h` of occupants, "same position, later" and "same body, later" are two questions about a report at
`(t, h t r)`.  The first asks at `(t', h t' r)`, and is settled iff the two occupants are joined.  The second asks at the
points `(t', k)` to which `(t, h t r)` continues, and is settled at each of them; there may be none, or several
(`Cascade.Reference.Identity.claimants`).

The bearer may be identified by its place in a relation or by an interval, whatever its material: `cont x y` then says
that `x` and `y` have the same place or the same interval, and this is what must persist, since `cont` is then an
equivalence and joins no further points.  For a passage or a chain of repairs `cont` relates only neighbouring
stages, and what must persist is the chain.  Which relation is right for a bearer is supplied, not derived.
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Cascade.Answer Agreement.CommonQuestion

theorem condition_carried_iff {D V : Type} [Nontrivial V] (cont : D → D → Prop) (x y : D) (v : V) :
    Field.Determined {c : D → V | (∀ a b, cont a b → c a = c b) ∧ c x = v} (fun c => c y) v ↔
      Relation.EqvGen cont x y := by
  refine ⟨fun h => ?_, fun h => ⟨⟨fun _ => v, fun _ _ _ => rfl, rfl⟩, fun c hc => ?_⟩⟩
  · by_contra hn
    obtain ⟨v', hv⟩ := exists_ne v
    obtain ⟨c, ⟨hx, hc⟩, hy⟩ := (compatible_values cont (fun a => {w | a = x → w = v})
      (fun _ => ⟨v, fun _ _ _ => rfl⟩) y v').2 fun a ha e => (hn (e ▸ ha.symm)).elim
    exact hv (hy.symm.trans (h.2 c ⟨hc, hx x rfl⟩))
  · exact (Language.Identifications.eq_of_eqvGen hc.1 h).symm.trans hc.2

end Cascade.State.Present
