import CascadeMemory.Observation.Necessity.NecessaryObservations
import CascadeMemory.Sufficiency.Descent.RepeatedChanges
import CascadeMemory.Agreement.Rejoining.RejoinedViews
import CascadeMemory.Deterioration.UnobservedEvents
import CascadeMemory.Matching.Pooling
import CascadeMemory.Answer.Polar.Statuses
import CascadeMemory.Family.Expansion.IntroducedDistinction
import CascadeMemory.Observation.Constancy.AllOrNone
import CascadeMemory.Assembly.Ports.PortSummary
import CascadeMemory.Support.Resolution.ResolvingSupports
import CascadeMemory.Support.Resolution.FiniteSupport
import CascadeMemory.Correspondence.Transfer.FamilyTransfer
import CascadeMemory.Answer.Coarse.CoarseRecordFields
import CascadeMemory.Organization.Correspondence.Readability

/-! Axiom audit of the modules imported above and the corpus modules they use: every constant
declared in them may depend only on `propext`, `Classical.choice`, `Quot.sound`.  A violation
(including `sorryAx`), or finding no constant to audit, is an error. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? c | continue
    if (`CascadeMemory).isPrefixOf env.header.moduleNames[i.toNat]! && !c.isInternal then
      n := n + 1
      if ci matches .thmInfo _ then thms := thms + 1
      for a in (← Lean.collectAxioms c) do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then bad := bad.push (c, a)
  if n == 0 then throwError "AUDIT FAILED: no constant audited"
  if bad.size > 0 then
    throwError "AUDIT FAILED: non-standard axioms {bad}"
  logInfo m!"AUDIT OK: {n} constants ({thms} theorems) audited; axioms ⊆ [propext, Classical.choice, Quot.sound]"
