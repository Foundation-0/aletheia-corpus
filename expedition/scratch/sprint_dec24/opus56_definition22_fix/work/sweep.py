import ast,sys,subprocess,tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
src=Path(sys.argv[1]).read_text(); tree=ast.parse(src); L=src.splitlines(keepends=True)
off=[0]
for l in L: off.append(off[-1]+len(l.encode()))
b=src.encode()
skip=set()
for n in ast.walk(tree):
    if isinstance(n,ast.Call) and getattr(n.func,'id','')=='q_str_dec':
        for a in n.args[1:]:
            skip|={id(x) for x in ast.walk(a)}
    if isinstance(n,(ast.JoinedStr,)): skip|={id(x) for x in ast.walk(n)}
M=[]
for n in ast.walk(tree):
    if id(n) in skip: continue
    if isinstance(n,ast.Constant) and type(n.value) is int:
        M.append((n.lineno,off[n.lineno-1]+n.col_offset,off[n.end_lineno-1]+n.end_col_offset,str(n.value+1)))
    if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Sub)):
        a=off[n.left.end_lineno-1]+n.left.end_col_offset; c=off[n.right.lineno-1]+n.right.col_offset
        t=b[a:c].decode(); u=t.replace('+','#').replace('-','+').replace('#','-')
        M.append((n.lineno,a,c,u))
def go(m):
    ln,a,c,r=m
    with tempfile.NamedTemporaryFile('wb',suffix='.py') as f:
        f.write(b[:a]+r.encode()+b[c:]); f.flush()
        try: x=subprocess.run([sys.executable,'-I','-B',f.name],capture_output=True,text=True,timeout=40)
        except subprocess.TimeoutExpired: return m,'timeout',''
    if x.returncode==0: return m,'SURV',x.stdout
    return m,'kill' if 'WICK_PHI' in x.stderr else 'crash',''
base=subprocess.run([sys.executable,'-I','-B',sys.argv[1]],capture_output=True,text=True).stdout
from collections import Counter
with ThreadPoolExecutor(14) as p: R=list(p.map(go,M))
print(Counter(s if s!='SURV' else('surv_same_output' if o==base else 'SURV_CHANGED_OUTPUT') for _,s,o in R))
for (ln,a,c,r),s,o in R:
    if s=='SURV': print('CHANGED' if o!=base else 'same   ',ln,repr(b[a:c].decode()),'->',r,'|',L[ln-1].strip()[:110])
