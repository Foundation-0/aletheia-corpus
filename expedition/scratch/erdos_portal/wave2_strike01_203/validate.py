import json,sys,os
sys.path.insert(0,os.getcwd())
import moment_oracle as m, kernels as k, distortion as d
a=[tuple(r[:2]) for r in json.load(open(os.environ['W']+'/pool.json'))]
r,b,g=m.reconstruct(a)
print(k.rows(a)==r,flush=True)
B,G=d.layers(r,k.factors)
T=[v for q in sorted(G) if (v:=d.charge(q,G[q]))]
U=m.recount(g)
print(U==T,len(T),len(U),sum(v[-1] for v in U))
for x,y in zip(T,U):
 if x!=y:print(x,y);break
