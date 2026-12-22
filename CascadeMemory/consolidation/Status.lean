/-! What the dump does not record about a declaration, read from the compiled corpus (facts.py, CE-39.4).

facts.py puts this after `import` lines and the definitions of DeclTrace.body.lean (for `stree`), so the statement
trees here are the ones search and the sweep match against.  One JSON line per declaration that has something to say:

    {"record": "decl", "name", "module", "doc"?, "form"?, "denies"?, "proof_head"?}
        form        not | not_forall | separation: the conclusion is `¬ X`, `¬ ∀ …`, or `∃ …, A ∧ ¬ B`
        denies      the statement it denies, as a tree (`∀ …, A → B` for a separation)
        proof_head  the theorem a proof is a direct application of
    {"record": "wanted", "name", "module", "statement", "tree", "proves", "refutes", "assumes", "assumes_not",
     "conditional", "equivalent", "undecided"} (and `conditional_not`, `equivalent_not`)
        each list names theorems; a relation holds when Lean finds the types definitionally equal.  `undecided` are
        those it could not decide within the limit, so an open statement is never called open on a timeout.

Nothing is inferred from a name or a docstring. -/

namespace CascadeStatus
open Lean Meta

def wantedType : Name := `Cascade.Wanted
def statementFn : Name := `Cascade.Wanted.statement

partial def conjuncts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else #[e]

/-- `X` when `e` is `¬ X` or `a ≠ b`. -/
def negated? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Not 1 then some (e.getArg! 0)
  else if e.isArrow && e.bindingBody!.isConstOf ``False then some e.bindingDomain!
  else if e.isAppOfArity ``Ne 3 then
    some (mkApp3 (mkConst ``Eq e.getAppFn.constLevels!) (e.getArg! 0) (e.getArg! 1) (e.getArg! 2))
  else none

partial def underExists (e : Expr) (xs : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 then
    match (e.getArg! 1).consumeMData with
    | .lam n t b _ => withLocalDeclD n t fun x => underExists (b.instantiate1 x) (xs.push x) k
    | _ => k xs e
  else k xs e

/-- The form of a conclusion that denies something, and what it denies. -/
def denied? (c : Expr) : MetaM (Option (String × Expr)) := do
  let c := c.consumeMData
  if let some x := negated? c then
    return some (if x.consumeMData.isForall then "not_forall" else "not", x)
  if !c.isAppOfArity ``Exists 2 then return none
  underExists c #[] fun ws body => do
    let cs := conjuncts body
    let some i := cs.findIdx? (fun e => (negated? e).isSome) | return none
    let pos := (List.range cs.size).filter (· != i) |>.map (cs[·]!)
    let goal := pos.foldr (fun a b => mkForall `h .default a b) (negated? cs[i]!).get!
    return some (if pos.isEmpty then "not_forall" else "separation", ← mkForallFVars ws goal)

/-- The heads a statement's conclusion can have as its definitions are unfolded: a cheap test before `isDefEq`. -/
def heads (env : Environment) (e : Expr) : NameSet := Id.run do
  let mut e := e
  let mut out : NameSet := {}
  for _ in [0:24] do
    while e.consumeMData.isForall do e := e.consumeMData.bindingBody!
    e := e.consumeMData.headBeta
    let .const c us := e.getAppFn | break
    out := out.insert c
    let some (.defnInfo v) := env.find? c | break
    e := (v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs
  return out

inductive Verdict | yes | no | unknown
  deriving BEq

def same (a b : Expr) : MetaM Verdict := do
  try
    let r ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <|
      withNewMCtxDepth (allowLevelAssignments := true) <| isDefEq a b
    return if r then .yes else .no
  catch _ => return .unknown

structure Want where
  name : Name
  prop : Expr
  heads : NameSet

def relations (env : Environment) (ws : Array Want) (ty : Expr) (hit : String → Name → IO Unit) :
    MetaM Unit := do
  -- is `e` the statement `p` (heads `hp`) of `w`?  The heads are compared first; `isDefEq` decides
  let is (e p : Expr) (hp : NameSet) (w : Want) : MetaM Bool := do
    let hs := heads env e
    unless hs.any hp.contains || (hs.contains statementFn && (e.find? (·.isConstOf w.name)).isSome) do return false
    match ← same e p with
    | .yes => return true
    | .no => return false
    | .unknown => hit "undecided" w.name; return false
  let test (e : Expr) (rel relNot : String) : MetaM Bool := do
    let mut found := false
    for w in ws do
      if ← is e w.prop w.heads w then
        hit rel w.name; found := true
      else if let some x := negated? e then
        if ← is x w.prop w.heads w then hit relNot w.name; found := true
      else if let some y := negated? w.prop then         -- `w` asks for `¬ y`, and `e` is `y`
        if ← is e y (heads env y) w then hit relNot w.name; found := true
    return found
  if ← test ty "proves" "refutes" then return
  forallTelescope ty fun xs c => do
    let mut hyp := false
    for i in [0:xs.size] do
      let t ← inferType xs[i]!
      -- what remains after a hypothesis is the statement itself: it holds under that condition
      if hyp && (← test (← mkForallFVars (xs.extract i xs.size) c) "conditional" "conditional_not") then return
      if ← isProp t then
        hyp := true
        discard <| test t "assumes" "assumes_not"
    if hyp then discard <| test c "conditional" "conditional_not"
    if c.isAppOfArity ``Iff 2 then
      discard <| test (c.getArg! 0) "equivalent" "equivalent_not"
      discard <| test (c.getArg! 1) "equivalent" "equivalent_not"

def treeOf (cache : IO.Ref (Std.HashMap Name (Array BinderInfo))) (e : Expr) : MetaM Json := do
  stree (← getEnv) cache (← IO.mkRef 4000) (← instantiateMVars e)

elab "#cascade_status" : command => Elab.Command.liftTermElabM do
  let env ← getEnv
  let some out ← IO.getEnv "CASCADE_STATUS_OUT" | throwError "CASCADE_STATUS_OUT unset"
  let some list ← IO.getEnv "CASCADE_STATUS_MODULES" | throwError "CASCADE_STATUS_MODULES unset"
  let mods : NameSet := (← IO.FS.lines list).foldl (fun s l => s.insert l.toName) {}
  let cache ← IO.mkRef ({} : Std.HashMap Name (Array BinderInfo))
  let h ← IO.FS.Handle.mk out .write
  let mut ws : Array Want := #[]
  let mut thms : Array (Name × ConstantInfo) := #[]
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !mods.contains m then continue
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      let mut row : List (String × Json) := []
      if let some d ← findDocString? env c then row := ("doc", Json.str d) :: row
      if ci.type.isConstOf wantedType && !ci.isCtor then
        let p := mkApp (mkConst statementFn) (mkConst c (ci.levelParams.map mkLevelParam))
        let v := match ci.value? with
          | some v => if v.consumeMData.getAppFn.isConstOf `Cascade.Wanted.mk then v.consumeMData.appArg! else p
          | none => p
        ws := ws.push ⟨c, v, heads env v⟩
      if let .thmInfo t := ci then
        thms := thms.push (c, ci)
        let extra ← try
            forallTelescope t.type fun xs concl => do
              match ← denied? concl with
              | some (form, x) => return [("form", Json.str form), ("denies", ← treeOf cache (← mkForallFVars xs x))]
              | none => return []
          catch _ => pure []
        row := extra ++ row
        let mut b := t.value
        while b.consumeMData.isLambda do b := b.consumeMData.bindingBody!
        if let .const k _ := b.consumeMData.getAppFn then
          if let some (.thmInfo _) := env.find? k then row := ("proof_head", Json.str k.toString) :: row
      if !row.isEmpty then
        n := n + 1
        h.putStrLn (Json.mkObj ([("record", Json.str "decl"), ("name", Json.str c.toString),
          ("module", Json.str m.toString)] ++ row)).compress
  if !ws.isEmpty then
    let hits ← IO.mkRef ({} : Std.HashMap (Name × String) (Array Json))
    for (c, ci) in thms do
      let us ← mkFreshLevelMVars ci.levelParams.length
      let ty := ci.type.instantiateLevelParams ci.levelParams us
      relations env ws ty fun rel w => hits.modify fun m =>
        let old := m.getD (w, rel) #[]
        if old.contains (Json.str c.toString) then m else m.insert (w, rel) (old.push (Json.str c.toString))
    let got ← hits.get
    for w in ws do
      let rel (r : String) : String × Json := (r, Json.arr (got.getD (w.name, r) #[]))
      let shown ← withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr w.prop)
      h.putStrLn (Json.mkObj ([("record", Json.str "wanted"), ("name", Json.str w.name.toString),
        ("module", Json.str ((env.getModuleIdxFor? w.name).elim "" fun i => env.header.moduleNames[i.toNat]!.toString)),
        ("statement", Json.str (toString shown)), ("tree", ← treeOf cache w.prop)] ++
        ["proves", "refutes", "assumes", "assumes_not", "conditional", "conditional_not", "equivalent",
         "equivalent_not", "undecided"].map rel)).compress
  h.flush
  logInfo m!"cascade status: {n} declarations, {ws.size} open statements, {thms.size} theorems"

end CascadeStatus

#cascade_status
