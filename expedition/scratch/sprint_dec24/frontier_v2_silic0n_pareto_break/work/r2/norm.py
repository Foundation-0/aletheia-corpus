import sys;sys.path.insert(0,'.')
from flow import *
from collections import defaultdict
intern={}
def normalize(d):
 drv={c[3][0]:c for c in d["cells"]}
 known={b:(p,i) for p,(dr,v) in d["ports"].items() if dr=="input" for i,b in enumerate(v)}
 known.update({"0":"0","1":"1"})
 def neg(x):
  if isinstance(x,str):return str(1-int(x))
  if x[0]=='!':return x[1]
  return ('!',x)
 def visit(b):
  if b in known:return known[b]
  t,_,pins,_=drv[b]
  args=[visit(x) for x in pins]
  if t=="C2":v=("c",intern.setdefault(frozenset(args),len(intern)))
  elif t=='BUF':v=args[0]
  elif t=='NOT':v=neg(args[0])
  else:
   if 'AND' in t:args=[neg(x) for x in args]
   terms=frozenset(y for x in args for y in (x[1] if x[0]=='|' else [x]) if y!='0')
   v='0' if not terms else next(iter(terms)) if len(terms)==1 else ('|',terms)
   if t in ('AND','NOR'):v=neg(v)
  known[b]=v
  return v
 for b in drv:visit(b)
 return known
loc,rx=map(load,('di_mac8','di_mac8_rx'));a,b=map(normalize,(loc,rx))
rev={x:i for i,x in b.items()};print(len(a),len(rev),sum(x in rev for x in a.values()))
print([p for p in loc['names'] if p.startswith(('x[','c['))])
for k in ('ga','gb','gacc','d2','d3','x[1]','x[2]','x[3]','x[4]','c[1]','c[2]','c[3]','c[4]','acc_next','done'):
 print(k,sum(a.get(i) in rev for i in loc['names'][k]), len(loc['names'][k]))
def neg(x):return x[1] if x[0]=='!' else ('!',x)
for k in ('x[1]','x[2]','x[3]','x[4]','c[1]','c[2]','c[3]','c[4]','rc','sum','go','skip','d2','d3'):
 print(k,[i for i in loc['names'][k] if i in a and a[i] not in rev and neg(a[i]) not in rev])
print([c for c in loc['cells'] if c[0]=='C2' and a[c[3][0]] not in rev][:6])
ra=defaultdict(list)
for k,v in loc["names"].items():
 for i,x in enumerate(v):
  if x in a:ra[a[x]].append(k+"_"+str(i))
drv={c[3][0]:c for c in rx["cells"]}
root=drv[rx['ports']['done'][1][0]]
def walk(y):
 if y not in drv:return [y]
 t,i,inputs,_=drv[y]
 if t=='C2' and i.startswith('c') and int(i[1:])>=3300:return [x for k in inputs for x in walk(k)]
 return [y]
outer=walk(root[2][1]);print(len(outer))
def simplify(y):
 if y not in drv:return [y]
 t,i,inputs,_=drv[y]
 if t=='OR':return [x for k in inputs for x in simplify(k)]
 return [y]
def explain(y):
 v=simplify(y)
 return [min(ra[b[walk(k)[0]]],key=len,default='?') for k in v]
for z in outer:print(z,explain(z))
nested=drv[outer[-1]][2]
print(nested,[len(walk(x)) for x in nested])
for i,z in enumerate(walk(nested[0])):print(i,z,explain(z))
for k in outer[:32]:
 print(k,[(p,drv.get(p,['in'])[0],len(walk(p))) for p in simplify(k)])
for k in walk(nested[0]):
 def orig(p):
  values=set(drv[q][2][0] if q in drv and drv[q][0]=='BUF' else q for q in walk(p))
  assert len(values)==1
  return next(iter(values))
 print(' '.join(str(orig(x)) for x in simplify(k)),end=';')
