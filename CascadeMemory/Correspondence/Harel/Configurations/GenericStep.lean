import CascadeMemory.Correspondence.Harel.Configurations

/-!
# The value-level step from transition data, uniformly

`opV` is written for `β` alone.  Here the step on meaning values is defined **from transition data** (`Trans`:
source, target, optional `in(g)` condition), with no reference to `β`, `stepβ` or the answer, and is compared with
the source step `Trans.fire` uniformly over **every** transition between two distinct sibling basic states of the
fragment and every guard `in(g)`, `g` any node, or none.

* The guard is read by **constituency**, executably `atomsBelow` (`ConstituentOf`): `in(g)` holds at a configuration
  value iff one of its entries is the tag of an atomic blob in `σ*(g)`.  This is Harel's `in(g)`
  (`inState_iff_atomsBelow`).
* The update replaces the source's tag by the target's in whichever coordinate holds it.

`opT_fire` is the bridge: for each such transition and each configuration, the source step and the value-level step
reach corresponding configurations with the same labelled outcome.  `opV_eq_opT` shows that `opV` is its instance at
`β`, on configurations.  Compound transitions (`α`'s synchronization of both components), exits and entries across
levels, events and data are outside this family.
-/

namespace Cascade.Correspondence.Harel.Configurations

open Cascade Cascade.FinHigraph

/-- `in(g)` at a configuration value, read through constituency under the tag model. -/
def inV (g : Fin 8) : Value (Fin 8) → Bool
  | .tup [.atom a, .atom d] => (atomsBelow Y19 tag g).contains a || (atomsBelow Y19 tag g).contains d
  | _ => false

/-- **Harel's `in(g)` is constituency**: for every node `g` and configuration, `g` is in the legal
configuration iff an entry of the configuration value lies below `g`. -/
theorem inState_iff_atomsBelow : ∀ (g : Fin 8) (c : Cfg), inState g c = inV g (enc c) := by
  decide

/-- The Cascade step from transition data. -/
def opT (t : Trans) : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if (match t.guard with | none => true | some g => inV g (.tup [.atom a, .atom d])) then
        if a = t.src then (.tup [.atom t.tgt, .atom d], true)
        else if d = t.src then (.tup [.atom a, .atom t.tgt], true)
        else (.tup [.atom a, .atom d], false)
      else (.tup [.atom a, .atom d], false)
  | v => (v, false)

/-- Source and target are distinct sibling basic states (of `A` or of `D`). -/
def sibling (s t : Fin 8) : Bool :=
  s != t && (((Y19.sub 1).contains s && (Y19.sub 1).contains t) ||
    ((Y19.sub 2).contains s && (Y19.sub 2).contains t))

/-- The guard coded by `Fin 9`: `8` is "no condition", `g < 8` is `in(g)`. -/
def guardOf (g : Fin 9) : Option (Fin 8) := if h : g.val < 8 then some ⟨g.val, h⟩ else none

set_option maxRecDepth 100000 in
theorem opT_fire : ∀ (s t : Fin 8) (g : Fin 9), sibling s t = true → ∀ c : Cfg,
    ∃ c' : Cfg, (Trans.fire ⟨s, t, guardOf g⟩ (ι c)) = (ι c', (opT ⟨s, t, guardOf g⟩ (enc c)).2) ∧
      (opT ⟨s, t, guardOf g⟩ (enc c)).1 = enc c' := by
  decide +kernel

theorem opV_eq_opT : ∀ c : Cfg, opV (enc c) = opT β (enc c) := by decide

/-- The unguarded variant is the instance at `βfree`; the two differ only through the guard. -/
theorem opT_free_ne : opT β (enc (.C, .E)) ≠ opT βfree (enc (.C, .E)) := by decide

end Cascade.Correspondence.Harel.Configurations
