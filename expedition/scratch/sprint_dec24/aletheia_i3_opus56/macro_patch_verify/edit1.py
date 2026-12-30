import sys
p='aletheia/hypothesis_witness.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
sub('''  /-- Predicates of the libraries that stand for a `∀` or `→` and are taken at their word. -/
  words : IO.Ref (Array String)
''','''  /-- Predicates of the libraries that stand for a `∀` or `→` and are taken at their word. -/
  words : IO.Ref (Array String)
  /-- For a constant that Lean adds to a theorem: the statement of that theorem, which is judged itself. -/
  base : Option Expr := none
''')
sub('''/-- Records that the premises `xs` need a witness, and what is known of it. -/
''','''/-- Whether the premises `xs` can be met whenever those of `base` can: each is one of them, or a predicate that
may be chosen freely, or says something of such a predicate and holds if that is always true. With `about`, a
conclusion, that has to be such a predicate as well: then it says nothing of its own. -/
def implied (xs : Array Expr) (base : Expr) (about : Option Expr := none) : MetaM Bool := do
  let steps ← IO.mkRef 2000
  let head (e : Expr) : MetaM Expr := forallTelescopeReducing e fun _ r => return r.getAppFn
  forallTelescopeReducing base fun ys _ => do
    let rec go (i : Nat) (old new free : Array Expr) : MetaM Bool := do
      if (← steps.modifyGet fun n => (n, n - 1)) == 0 then return false
      if h : i < xs.size then
        let x := xs[i]
        let t := (← inferType x).replaceFVars old new
        for y in ys do
          let saved ← saveState
          if ← isDefEq t (← inferType y) then
            if ← go (i + 1) (old.push x) (new.push y) free then return true
          saved.restore
        let h ← head t
        if h.isSort then return ← go (i + 1) old new (free.push x)
        return free.contains h && (← go (i + 1) old new free)
      else match about with
        | some e => return free.contains (← head e)
        | none => return true
    go 0 #[] #[] #[]

/-- The names a companion may have. One made by the same macro expansion has the same macro scopes. -/
def companions (claim : Name) (suffix : String) : Array Name :=
  let add : Name → Name
    | .str p s => .str p (s ++ suffix)
    | n => .str n suffix
  let view := extractMacroScopes claim
  let own := { view with name := add view.name }.review
  if view.scopes.isEmpty then #[own] else #[own, add view.name]

/-- Records that the premises `xs` need a witness, and what is known of it. -/
''')
sub('''  if (← j.asked.get).contains closed then return
''','''  if (← j.asked.get).contains closed then return
  if let some base := j.base then
    if ← withoutModifyingState (implied xs base) then return
''')
sub('''  let companion := match j.claim with
    | .str p s => Name.str p (s ++ suffix)
    | n => .str n suffix
  let common := [("leading", toJson leading), ("suffix", toJson suffix), ("premises", toJson (← shown xs))]
''','''  let names := companions j.claim suffix
  let companion := (names.find? (← getEnv).contains).getD names[0]!
  let common := [("leading", toJson leading), ("suffix", toJson suffix), ("premises", toJson (← shown xs)),
    ("companion", toJson (toString companion))]
''')
sub('''def judge (library : Array Bool) (claim : Name) (suffix : String) : MetaM Json := do
''','''def judge (library : Array Bool) (claim : Name) (suffix : String) (base : Option Expr := none) : MetaM Json := do
''')
sub('''    rows := ← IO.mkRef #[], words := ← IO.mkRef #[] }
''','''    rows := ← IO.mkRef #[], words := ← IO.mkRef #[], base }
''')
new=r'''/-! ### What the source text does not show

A macro, an `elab` command, an attribute, `deriving`, `where` and `let rec` make theorems that no `theorem` in the
text announces, and code can add one to the environment without any command. So all constants of the audited
modules are looked at. One is left out only if its content shows that it needs no witness. A name shows nothing:
`theorem foo.eq_1` and `theorem foo._proof_1` are legal Lean. -/

/-- The constants of one audited module that a command wrote, with the line: `theorem`, `def`, `instance`, also
one that comes out of a macro. What Lean adds to them on its own is not recorded there. -/
def written (env : Environment) (i : ModuleIdx) : NameMap Nat :=
  (declRangeExt.getModuleEntries (level := .server) env i).foldl (init := {}) fun m (n, r) => m.insert n r.range.pos.line

/-- Whether `n` is a name that Lean gives to a step of a proof or a definition. -/
def internal (n : Name) : Bool := match (extractMacroScopes n).name with
  | .str _ s => s.startsWith "_" || s.startsWith "match_"
  | _ => false

/-- Whether `c` is a field of a structure, read off its value: the structure itself is pinned and says the same. -/
def projects (c : ConstantInfo) : MetaM Bool := do
  let .str s f := c.name | return false
  let some (.inductInfo d) := (← getEnv).find? s | return false
  let ([k], some v) := (d.ctors, c.value? (allowOpaque := true)) | return false
  let fields ← forallTelescope (← getConstInfo k).type fun xs _ => xs.mapM (·.fvarId!.getUserName)
  lambdaTelescope v fun xs b => match b.consumeMData with
    | .proj t i x => return t == s && xs.size == d.numParams + 1 && xs.back? == some x &&
        (fields[d.numParams + i]?.map (·.eraseMacroScopes)) == some (.mkSimple f)
    | _ => return false

/-- One step of a function that is defined by well-founded recursion, which does not reduce by itself. -/
partial def unrolled (e : Expr) (steps : Nat := 8) : MetaM (Option Expr) := do
  let e ← whnfCore e
  for (fix, rule) in [(``WellFounded.fix, ``WellFounded.fix_eq), (`WellFounded.Nat.fix, `WellFounded.Nat.fix_eq)] do
    if e.getAppFn.isConstOf fix && (← getEnv).contains rule then
      let (_, _, t) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels rule))
      let args := t.getAppArgs
      if args.size == 3 then if ← isDefEq args[1]! e then return some (← instantiateMVars args[2]!).headBeta
  if steps == 0 then return none
  let some e ← unfoldDefinition? e | return none
  unrolled e (steps - 1)

/-- Whether an assumption cannot hold because of the constructors in it: `succ n = 0 → False` does not say
anything, `0 = 0 → False` cannot hold. -/
def excluded (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let holds ← withoutModifyingState do
      let (ms, _, r) ← forallMetaTelescopeReducing d.type
      if ms.isEmpty || !r.isConstOf ``False then return false
      ms.allM fun m => do
        let t ← instantiateMVars (← inferType m)
        unless ← isProp t do return true
        if t.isAppOfArity ``Eq 3 then return ← isDefEq t.appFn!.appArg! t.appArg!
        if t.isAppOfArity ``HEq 4 then return (← isDefEq t.appFn!.appFn!.appFn!.appArg! t.appFn!.appArg!) && (← isDefEq t.appFn!.appFn!.appArg! t.appArg!)
        (← getLCtx).anyM fun d => return !d.isImplementationDetail && (← isDefEq d.type t)
    if holds then return true
  return false

/-- Whether the goal is true by computation, for all values of its variables. Of the premises only equations are
used, to put one side for the other, and to leave out constructors that they exclude. So premises that contradict
each other do not help. The result is the number of cases that were computed, `none` if one of them failed.
This is what an equation of a definition (`f.eq_1`), `C.inj`, `C.injEq` or `C.sizeOf_spec` is by nature. -/
partial def computed (steps : IO.Ref Nat) (g : MVarId) : MetaM (Option Nat) := do
  if (← steps.modifyGet fun n => (n, n - 1)) == 0 then return none
  let (_, g) ← g.intros
  let some g ← g.substEqs | return some 0
  if ← excluded g then return some 0
  g.withContext do
    let all (ts : List Expr) : MetaM (Option Nat) := do
      let mut n := 0
      for t in ts do
        let some k ← computed steps (← mkFreshExprSyntheticOpaqueMVar t).mvarId! | return none
        if k == 0 then return none
        n := n + k
      return some n
    let same (a b : Expr) : MetaM Bool := withTransparency .all do
      if let some a ← unrolled a then if ← withoutModifyingState (isDefEq a b) then return true
      withoutModifyingState (isDefEq a b)
    let t ← whnfR (← g.getType)
    if t.isConstOf ``True then return some 1
    if t.isAppOfArity ``And 2 then return ← all [t.appFn!.appArg!, t.appArg!]
    if t.isAppOfArity ``HEq 4 then
      if ← same t.appFn!.appFn!.appFn!.appArg! t.appFn!.appArg! then if ← same t.appFn!.appFn!.appArg! t.appArg! then return some 1
    if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Iff 2 then
      let (a, b) := (t.appFn!.appArg!, t.appArg!)
      if ← same a b then return some 1
      if ← isProp a then return ← all [← mkArrow a b, ← mkArrow b a]
    -- Stuck on a variable. Those of which something is excluded come first.
    let mut first := #[]
    let mut then_ := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || (← isProp d.type) || !((← whnf d.type).getAppFn.constName?.any (← getEnv).isInductive) then continue
      let sides ← (← getLCtx).anyM fun h => return !h.isImplementationDetail && (← isProp h.type) && h.type.containsFVar d.fvarId
      if sides then first := first.push d.fvarId else if t.containsFVar d.fvarId then then_ := then_.push d.fvarId
    for x in first ++ then_ do
      let some cases ← observing? (g.cases x) | continue
      let mut n := 0
      for c in cases do
        let some k ← computed steps c.mvarId | return none
        n := n + k
      return some n
    return none

/-- The statement that a constant which Lean adds to `n` is about, by the name it is added to: `(statement, true)`
if that is a type or a function, so that only a conclusion about any predicate is free of content. -/
def addedTo (n : Name) (judged : Name → Bool) : MetaM (Option (Expr × Bool)) := do
  let view := extractMacroScopes n
  let .str p s := view.name | return none
  let env ← getEnv
  let some parent := [p, { view with name := p }.review].find? env.contains | return none
  let some info := env.find? parent | return none
  let type := info.type.instantiateLevelParams info.levelParams (← info.levelParams.mapM fun _ => mkFreshLevelMVar)
  let made := ["casesOn", "recOn", "brecOn", "induct", "fun_cases", "induct_unfolding", "fun_cases_unfolding"].any fun w =>
    s == w || (s.startsWith (w ++ "_") && (s.drop (w.length + 1)).all Char.isDigit)
  match info with
  | .thmInfo _ => return if judged parent && internal n then some (type, false) else none
  | .inductInfo _ => if !made then return none else forallTelescope type fun xs _ => do
    let self := mkAppN (mkConst parent (← mkFreshLevelMVars info.levelParams.length)) xs
    return some (← withLocalDeclD `self self fun x => mkForallFVars (xs.push x) (mkConst ``True), true)
  | .defnInfo _ => return if made || internal n then some (type, true) else none
  | _ => return none

/-- An exact text for a term, without the names of bound variables and without positions. Equal terms are written
once, so that it cannot grow out of proportion. -/
partial def spelled (e : Expr) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  if let .mdata _ e := e then return ← spelled e
  if let some n := (← get).1[e]? then return n
  let text ← match e with
    | .bvar i => pure s!"b {i}"
    | .sort u => pure s!"s {u}"
    | .const c us => pure s!"c {c} {us}"
    | .app f a => do pure s!"a {← spelled f} {← spelled a}"
    | .lam _ t b bi => do pure s!"l {repr bi} {← spelled t} {← spelled b}"
    | .forallE _ t b bi => do pure s!"p {repr bi} {← spelled t} {← spelled b}"
    | .letE _ t v b _ => do pure s!"z {← spelled t} {← spelled v} {← spelled b}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .lit (.strVal s) => pure s!"t {repr s}"
    | .proj t i x => do pure s!"f {t} {i} {← spelled x}"
    | e => pure s!"? {e}"
  modifyGet fun (seen, lines) => (lines.size, seen.insert e lines.size, lines.push text)

/-- The constants of the audited modules `modules` that are propositions and not in `asked`: a row for each claim,
and the number of those that need no witness. `run` runs one question, and gives `none` if that fails. -/
def unscanned (env : Environment) (library : Array Bool) (modules : Array Name) (asked : NameSet) (suffix : String)
    (run : {α : Type} → MetaM α → IO (Except String α)) (say : Json → IO Unit) : IO Nat := do
  let mut lines : NameMap Nat := {}
  let mut all : Array (Name × ConstantInfo) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless modules.contains m do continue
    lines := (written env i).foldl (init := lines) fun o n l => o.insert n l
    all := all ++ env.header.moduleData[i]!.constants.map (m, ·)
  -- A step is a part of what uses it, as a `have` is: it counts as such only if something else is built on it.
  let step (n : Name) : Bool := internal n && !lines.contains n
  let known : NameMap ConstantInfo := all.foldl (init := {}) fun o (_, c) => o.insert c.name c
  let mut used : NameSet := {}
  let mut todo := all.filterMap fun (_, c) => if step c.name then none else some c
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    for n in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if step n && !used.contains n then
        used := used.insert n
        if let some c := known.find? n then todo := todo.push c
  let judged (n : Name) : Bool := !step n && (known.contains n || ((env.getModuleIdxFor? n).map fun i => library.getD i.toNat false).getD false)
  let mut auxiliary := 0
  let mut done : NameSet := asked
  for (m, c) in all do
    if done.contains c.name || c matches .ctorInfo _ | .recInfo _ | .inductInfo _ | .quotInfo _ then continue
    done := done.insert c.name
    match ← run (isProp c.type) with
    | .ok false => continue
    | _ => pure ()
    let byHand := lines.contains c.name
    let free ← run (α := Bool) do
      if ← projects c then return true
      if byHand then return false
      if used.contains c.name then return true
      -- `C._flat_ctor` says what the constructor says.
      if let .str p _ := c.name then
        if let some k := (← getEnv).find? p then
          if (k matches .ctorInfo _) && k.levelParams == c.levelParams && k.type == c.type then return true
      let g ← mkFreshExprSyntheticOpaqueMVar c.type
      return (← computed (← IO.mkRef 64) g.mvarId!).any (· != 0)
    if free matches .ok true then auxiliary := auxiliary + 1; continue
    let row ← run (α := Option Json) do
      let base ← if byHand then pure none else addedTo c.name judged
      let mut own := none
      if let some (type, loose) := base then
        if loose then
          let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
          if ← forallTelescopeReducing (c.type.instantiateLevelParams c.levelParams levels) fun xs r => implied xs type (some r) then return none
        else own := some type
      let row ← judge library c.name suffix own
      if own.isSome && row.getObjValD "telescopes" == Json.arr #[] then return none
      let (_, _, text) := (spelled c.type).run ({}, #[])
      return some (row.mergeObj (.mkObj [("statement", toJson (s!"{c.levelParams}" :: text.toList)),
        ("axioms", toJson ((← collectAxioms c.name).map toString))]))
    if row matches .ok none then auxiliary := auxiliary + 1; continue
    let shown := (extractMacroScopes ((privateToUserName? c.name).getD c.name)).name
    let place := Json.mkObj [("claim", toString c.name), ("unscanned", true), ("name", toString shown),
      ("private", isPrivateName c.name), ("module", toString m), ("line", toJson ((lines.find? c.name).getD 1))]
    match row with
    | .ok (some row) => say (row.mergeObj place)
    | .ok none => pure ()
    | .error e => say (place.mergeObj (.mkObj [("status", "failed"), ("error", e)]))
  return auxiliary

unsafe def main (args : List String) : IO UInt32 := do
'''
sub('unsafe def main (args : List String) : IO UInt32 := do\n',new)
i=s.index("  let suffix : String ← field json \"suffix\"\n"); j=s.index('  return 0\n"""',i)
s=s[:i]+r'''  let suffix : String ← field json "suffix"
  let run {α : Type} (x : MetaM α) : IO (Except String α) := do
    try
      let context : Core.Context := { fileName := "", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 8192 }
      return .ok (← x.run'.toIO context { env }).1
    catch e => return .error (toString e)
  let mut asked : NameSet := {}
  for row in (← field json "claims" : Array Json) do
    let key : String ← field row "key"
    let name := (← field row "name" : String).toName
    let inner := mkPrivateNameCore (← field row "module" : String).toName name
    -- In a file of the module system a theorem that is not `public` has a private name as well.
    let claim := if !(← field row "private" : Bool) && env.contains name then name else inner
    asked := asked.insert claim
    let said := match ← run (judge library claim suffix) with
      | .ok row => row
      | .error e => .mkObj [("status", "failed"), ("error", e)]
    IO.println (said.setObjVal! "claim" key).compress
  let auxiliary ← unscanned env library (modules.map String.toName) asked suffix run fun row => IO.println row.compress
  -- Without this last line the answer is not complete.
  IO.println (Json.mkObj [("claim", ""), ("status", "done"), ("auxiliary", toJson auxiliary)]).compress
'''+s[j:]
open(p,'w',encoding='utf-8').write(s)
