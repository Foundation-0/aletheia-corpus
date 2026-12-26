import json,sys,os,hashlib
from fractions import Fraction as F
sys.path.insert(0,os.getcwd())
import kernels,projection,distortion
a=[tuple(r[:2]) for r in json.load(open(os.environ['W']+'/pool.json'))]
print(len(a),hashlib.sha256(json.dumps(a).encode()).hexdigest())
L=kernels.rows(a)
B,G=distortion.layers(L,kernels.factors)
H=projection.base_bound(B)
print(H,len(G),flush=True)
T=[r for q in sorted(G) if (r:=distortion.charge(q,G[q]))]
print(T[:5],T[-1])
S=sum(r[-1] for r in T)
print(S,H+F(S,10**16),int((1-H-F(S,10**16))*14000),sum(r[4] for r in T),flush=True)
for n in [5040,55440,720720,1441440]:
 R=[r for r in L if n%r[1]==0]
 print(len(R),sum(F(1,r[1]) for r in R),projection.project(R,n) if n!=55440 else '')
