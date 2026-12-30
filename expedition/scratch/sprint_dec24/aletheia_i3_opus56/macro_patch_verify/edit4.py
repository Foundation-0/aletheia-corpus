p='aletheia/hypothesis_witness.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
# (a) every list of premises that is asked of the parent theorem counts
sub('''  /-- For a constant that Lean adds to a theorem: the statement of that theorem, which is judged itself. -/
  base : Option Expr := none
''','''  /-- For a constant that Lean adds to a theorem: the lists of premises of that theorem, which is judged itself. -/
  base : Array Expr := #[]
''')
sub('''  if let some base := j.base then
    if ← withoutModifyingState (implied xs base) then return
''','''  if ← j.base.anyM fun b => withoutModifyingState (implied xs b) then return
''')
sub('''def judge (library : Array Bool) (claim : Name) (suffix : String) (base : Option Expr := none) : MetaM Json := do
  let some info := (← getEnv).find? claim | return .mkObj [("status", "unknown")]
  unless ← isProp info.type do return .mkObj [("status", "not_a_proposition")]
''','''/-- What is known of the claim, and its lists of premises. -/
def judge (library : Array Bool) (claim : Name) (suffix : String) (base : Array Expr := #[]) : MetaM (Json × Array Expr) := do
  let some info := (← getEnv).find? claim | return (.mkObj [("status", "unknown")], #[])
  unless ← isProp info.type do return (.mkObj [("status", "not_a_proposition")], #[])
''')
sub('''  return .mkObj [("status", "read"), ("telescopes", toJson (← j.rows.get)), ("library_words", toJson (← j.words.get))]
''','''  return (.mkObj [("status", "read"), ("telescopes", toJson (← j.rows.get)), ("library_words", toJson (← j.words.get))], ← j.asked.get)
''')
sub('''      | .ok row => row
      | .error e => .mkObj [("status", "failed"), ("error", e)]
    IO''','''      | .ok (row, _) => row
      | .error e => .mkObj [("status", "failed"), ("error", e)]
    IO''')
# (e) compute first, exclude afterwards; (g) equal decision procedures
sub('''  if ← excluded g then return some 0
  g.withContext do
''','''  g.withContext do
''')
sub('''    -- Stuck on a variable. Those of which something is excluded come first.
''','''    if ← excluded g then return some 0
    -- Stuck on a variable. Those of which something is excluded come first.
''')
sub('''    let same (a b : Expr) : MetaM Bool := withTransparency .all do
''','''    -- Two decision procedures for the same proposition are equal.
    let mut (old, new) := ((#[], #[]) : Array Expr × Array Expr)
    for d in ← getLCtx do
      if ← forallTelescopeReducing d.type fun _ r => return r.isAppOf ``Decidable then
        if let some x ← new.findM? fun x => do isDefEq (← inferType x) d.type then (old, new) := (old.push d.toExpr, new.push x)
        else (old, new) := (old.push d.toExpr, new.push d.toExpr)
    let same (a b : Expr) : MetaM Bool := withTransparency .all do
      let (a, b) := (a.replaceFVars old new, b.replaceFVars old new)
''')
# (c)
sub('''/-- One step of a function that is defined''','''/-- Whether `C._flat_ctor` is no more than the constructor `C` put on its own premises, read off its value. -/
def rebuilds (c : ConstantInfo) : MetaM Bool := do
  let (.str p "_flat_ctor", some v) := (c.name, c.value? (allowOpaque := true)) | return false
  let env ← getEnv
  let rec only (e : Expr) : MetaM Bool := do
    let f := e.getAppFn
    if f.isFVar then return true
    unless f.constName?.any fun k => env.find? k matches some (.ctorInfo _) do return false
    e.getAppArgs.allM fun a => return !(← isProof a) || (← only a)
  lambdaTelescope v fun _ b => return b.getAppFn.isConstOf p && (← only b)

/-- One step of a function that is defined''')
sub('''      -- `C._flat_ctor` says what the constructor says.
      if let .str p _ := c.name then
        if let some k := (← getEnv).find? p then
          if (k matches .ctorInfo _) && k.levelParams == c.levelParams && k.type == c.type then return true
      if ← sizes c.type then return true
''' if False else '''      -- `C._flat_ctor` says what the constructor says.
      if let .str p _ := c.name then
        if let some k := (← getEnv).find? p then
          if (k matches .ctorInfo _) && k.levelParams == c.levelParams && k.type == c.type then return true
''','''      if ← rebuilds c then return true
''')
# (f) parents, and what they are asked
i=s.index('/-- The statement that a constant which Lean adds to `n` is about,'); j=s.index('/-- An exact text for a term')
s=s[:i]+r'''/-- What the premises of `n` are measured by, if Lean adds it to another constant, told by its name. For a step of a
theorem that is judged itself: the lists of premises of that theorem. For an induction or case principle of a type
or a function: its arguments, with `true`, because then the conclusion has to be about any predicate, and so have
no content of its own. -/
def addedTo (n : Name) (library : Array Bool) (judged : Name → Bool) : MetaM (Array Expr × Bool) := do
  let view := extractMacroScopes n
  let .str p s := view.name | return (#[], false)
  let env ← getEnv
  let names := [p, { view with name := p }.review]
  let some parent := (names ++ names.filterMap privateToUserName?).find? env.contains | return (#[], false)
  let some info := env.find? parent | return (#[], false)
  let type := info.type.instantiateLevelParams info.levelParams (← info.levelParams.mapM fun _ => mkFreshLevelMVar)
  let principle := ["casesOn", "recOn", "brecOn", "induct", "fun_cases", "induct_unfolding", "fun_cases_unfolding"].any fun w =>
    s == w || (s.startsWith (w ++ "_") && (s.drop (w.length + 1)).all Char.isDigit)
  match info with
  | .thmInfo _ =>
    if !judged parent || !internal n then return (#[], false)
    return (#[type] ++ (← judge library parent "").2, false)
  | .inductInfo _ => if !principle then return (#[], false) else forallTelescope type fun xs _ => do
    let self := mkAppN (mkConst parent (← mkFreshLevelMVars info.levelParams.length)) xs
    return (#[← withLocalDeclD `self self fun x => mkForallFVars (xs.push x) (mkConst ``True)], true)
  | .defnInfo _ => return if principle || internal n then (#[type], true) else (#[], false)
  | _ => return (#[], false)

'''+s[j:]
i=s.index('      let base ← if byHand then pure none else addedTo'); j=s.index('      let (_, _, text) := (spelled')
s=s[:i]+'''      let (base, loose) ← if byHand then pure (#[], false) else addedTo c.name library judged
      if loose then
        let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
        if ← forallTelescopeReducing (c.type.instantiateLevelParams c.levelParams levels) fun xs r => base.anyM (implied xs · (some r)) then return none
      let (row, _) ← judge library c.name suffix (if loose then #[] else base)
      if internal c.name && !byHand && row.getObjValD "telescopes" == Json.arr #[] then return none
'''+s[j:]
open(p,'w',encoding='utf-8').write(s)
