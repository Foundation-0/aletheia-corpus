p='aletheia/hypothesis_witness.py'; s=open(p,encoding='utf-8').read()
def sub(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
sub('''    let mut first := #[]
    let mut then_ := #[]
''','''    let env ← getEnv
    let splits (t : Expr) : Bool := t.getAppFn.constName?.any fun c => env.find? c matches some (.inductInfo _)
    let mut first := #[]
    let mut then_ := #[]
''')
sub('''(← isProp d.type) || !((← whnf d.type).getAppFn.constName?.any (← getEnv).isInductive) then continue''','''(← isProp d.type) || !splits (← whnf d.type) then continue''')
sub('''      return (← computed (← IO.mkRef 64) g.mvarId!).any (· != 0)
''','''      withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000000 }) do
        return (← computed (← IO.mkRef 64) g.mvarId!).any (· != 0)
''')
open(p,'w',encoding='utf-8').write(s)
