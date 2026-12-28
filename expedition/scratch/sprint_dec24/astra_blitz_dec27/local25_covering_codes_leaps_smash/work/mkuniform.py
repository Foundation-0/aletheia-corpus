import json
from pathlib import Path
from parse import *
records=json.load(open('dual'))
lines=[]
tab=['q\tn\tR\ttable\tupper\tlower\tm\tnumerator\tdenominator']
tree=['q\tn\tR\tpath\tcosts\tleaves']
for q,n,r,m,root in records:
 def node(s,l,x,path):
  ww,subs=x
  f=ww[::-1]
  T=f[0]
  name='row_'+str(q)+'_'+str(n)+'_'+path
  pieces=[]
  leaf=[]
  for a,sub in enumerate(subs):
   h=s-a
   if T<=0:break
   if l==3:
    lam=sub
    v=max(lam*(3*h*(i+j)-4*i*j)-2*f[2]*max(i,j) for i in range(h+1) for j in range(h+1))
    leaf.append(str(lam)+':'+str(v))
    term=f'(three (l := {lam}) (t := {v}) (by decide +kernel) (by decide +kernel) (by decide +kernel))'
    if not (lam<=f[3] and 2*T+h*v<=2*lam*h**3):raise ValueError((q,T,lam,h,v))
   else:
    c=node(h,l-1,sub,path+str(a))
    term=f'(push {c} (by decide +kernel) (by decide +kernel))'
   pieces.append(term)
   T=max(0,T-f[1])
  if T:raise ValueError(T)
  code=f'(doneScore _ _ _)'
  for term in reversed(pieces):
   code=f'(branch (by decide +kernel) (by decide +kernel)\n  {code}\n  {term})'
  tree.append('\t'.join(map(str,[q,n,r,path,','.join(map(str,f)),','.join(leaf) or '-'])))
  lines.append(f'private theorem {name} : Score {s} {l} {f[0]} (atCost {f}) :=\n  {code}\n')
  return name
 name=node(q,m,root,'r')
 f=root[0][::-1]
 N=q**(n-m)*f[0]
 for _ in range(n-m):f=[q*f[0]]+[a+(q-1)*b for a,b in zip(f,f[1:]+[0])]
 L=f[n-r]
 Z=(N+L-1)//L
 lo,hi=P[q,n,r]
 if Z<=lo or (q,n,r) in ex:raise ValueError((q,Z,lo))
 tab.append('\t'.join(map(str,[q,n,r,lo,hi,Z,m,N,L])))
 lines.append(f'''theorem uniform_{q}_{n}_{r} : Bound {q} {n} {r} {Z} :=
  finalBound (p := {n-m}) (r := {r}) (M := {Z-1}) {name} (by decide +kernel)
#print axioms uniform_{q}_{n}_{r}
''')
Path('instances').write_text('\n'.join(lines)+'\nend Uniform\n')
Path('../deliverable/data/uniform.tsv').write_text('\n'.join(tab)+'\n')
Path('../deliverable/data/tree.tsv').write_text('\n'.join(tree)+'\n')
