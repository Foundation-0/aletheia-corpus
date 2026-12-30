p='aletheia/hypothesis_witness.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
sub('''  let some g ← g.substEqs | return some 0
''','''  let some g ← (← g.casesAnd).substEqs | return some 0
''')
sub('''/-- The statement that a constant which Lean adds to `n` is about,''','''/-- Whether `type` is the statement of `C.sizeOf_spec`: the size of `C ..` is 1 and the sizes of its fields. For a
nested inductive type it is true, but not by computation. -/
def sizes (type : Expr) : MetaM Bool := forallTelescope type fun xs r => do
  unless r.isAppOfArity ``Eq 3 && r.appFn!.appArg!.isAppOfArity ``sizeOf 3 do return false
  let made := r.appFn!.appArg!.appArg!
  let some (.ctorInfo k) := made.getAppFn.constName?.bind (← getEnv).find? | return false
  let args := made.getAppArgs
  unless args.size == k.numParams + k.numFields && args == xs.extract 0 args.size do return false
  unless ← (xs.extract args.size xs.size).allM fun x => return (← inferType x).getForallBody.isAppOf ``SizeOf do return false
  let rec sum (e : Expr) : Array Expr := if e.isAppOfArity ``HAdd.hAdd 6 then sum e.appFn!.appArg! ++ sum e.appArg! else #[e]
  let parts := sum r.appArg!
  let fields ← (args.extract k.numParams args.size).filterM fun x => do
    let t ← inferType x
    return !(← isProp t) && !(← x.fvarId!.getBinderInfo).isInstImplicit && !(← forallTelescopeReducing t fun _ r => return r.isSort)
  return parts[0]?.any (·.nat? == some 1) && (parts.extract 1 parts.size).all (·.isAppOfArity ``sizeOf 3) &&
    (parts.extract 1 parts.size).map (·.appArg!) == fields

/-- The statement that a constant which Lean adds to `n` is about,''')
sub('''  -- A step is a part of what uses it, as a `have` is: it counts as such only if something else is built on it.
  let step (n : Name) : Bool := internal n && !lines.contains n
''','''  -- A step is a part of what uses it, as a `have` is: it counts as such only if something else is built on it.
  let steps : NameSet ← all.foldlM (init := {}) fun o (_, c) => do
    if !internal c.name || lines.contains c.name || (← run (isProp c.type)) matches .ok false then return o
    return o.insert c.name
  let step := steps.contains
''')
sub('''      withCurrHeartbeats <| withTheReader Core.Context''','''      if ← sizes c.type then return true
      withCurrHeartbeats <| withTheReader Core.Context''')
open(p,'w',encoding='utf-8').write(s)
