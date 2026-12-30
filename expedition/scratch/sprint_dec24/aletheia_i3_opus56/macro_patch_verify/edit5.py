p='aletheia/hypothesis_witness.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
sub('''/-- Whether `C._flat_ctor` is no more''','''/-- Whether the proof `e` consists of constructors and assumptions. -/
partial def assembled (e : Expr) : MetaM Bool := do
  if e.getAppFn.isFVar then return true
  let env ← getEnv
  unless e.getAppFn.constName?.any (fun k => env.find? k matches some (.ctorInfo _)) do return false
  e.getAppArgs.allM fun a => return !(← isProof a) || (← assembled a)

/-- Whether `C._flat_ctor` is no more''')
sub('''  let env ← getEnv
  let rec only (e : Expr) : MetaM Bool := do
    let f := e.getAppFn
    if f.isFVar then return true
    unless f.constName?.any fun k => env.find? k matches some (.ctorInfo _) do return false
    e.getAppArgs.allM fun a => return !(← isProof a) || (← only a)
  lambdaTelescope v fun _ b => return b.getAppFn.isConstOf p && (← only b)
''','''  lambdaTelescope v fun _ b => return b.getAppFn.isConstOf p && (← assembled b)
''')
open(p,'w',encoding='utf-8').write(s)
