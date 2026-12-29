import json
from fractions import Fraction
from itertools import product
SRC='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/data/'
q=json.load(open(SRC+'q444.json')); st=json.load(open(SRC+'structure.json')); core=json.load(open(SRC+'core.json'))
terms=[tuple([Fraction(x) for x in v] for v in tr) for tr in zip(q['U'],q['V'],q['W'])]
A=[];B=[]
for tr in terms:
    if all(x.denominator==1 for v in tr for x in v): A.append([[int(x) for x in v] for v in tr])
    else: B.append(tr)
assert len(A)==32 and len(B)==16
def tensor(ts,n):
    t=[[[0]*n for _ in range(n)] for _ in range(n)]
    for a,b,c in ts:
        for i in range(n):
            if a[i]:
                for j in range(n):
                    if b[j]:
                        for k in range(n): t[i][j][k]+=a[i]*b[j]*c[k]
    return t
mm=[[[0]*16 for _ in range(16)] for _ in range(16)]
for i,j,k in product(range(4),repeat=3): mm[4*i+j][4*j+k][4*k+i]=1
TA=tensor(A,16); TBf=tensor(B,16)
TB=[[[mm[a][b][c]-TA[a][b][c] for c in range(16)] for b in range(16)] for a in range(16)]
assert all(TB[a][b][c]==TBf[a][b][c] for a,b,c in product(range(16),repeat=3))
# scaled dyadic ambient: 4*TB = sum (2u)(2v)(w)?  check denominators
Bint=[]
for u,v,w in B:
    du=max(x.denominator for x in u); dv=max(x.denominator for x in v); dw=max(x.denominator for x in w)
    assert (du,dv,dw)==(2,2,1),(du,dv,dw)
    Bint.append([[int(2*x) for x in u],[int(2*x) for x in v],[int(x) for x in w]])
T4=tensor(Bint,16); assert all(T4[a][b][c]==4*TB[a][b][c] for a,b,c in product(range(16),repeat=3))
rows=st['rows']; P=st['embeddings']
Tc=[[[TB[rows[0][i]][rows[1][j]][rows[2][k]] for k in range(8)] for j in range(8)] for i in range(8)]
assert Tc==core
# embedding check
for a,b,c in product(range(16),repeat=3):
    s=sum(P[0][a][i]*P[1][b][j]*P[2][c][k]*core[i][j][k] for i in range(8) for j in range(8) for k in range(8) if core[i][j][k])
    assert s==TB[a][b][c]
print('embed ok')
D16=[[[u[r] for r in rows[0]],[v[r] for r in rows[1]],[w[r] for r in rows[2]]] for u,v,w in Bint]
assert tensor(D16,8)==[[[4*core[i][j][k] for k in range(8)] for j in range(8)] for i in range(8)]
I17=[[[int(x) for x in line.split()][h:h+8] for h in (0,8,16)] for line in open(SRC+'integer17.txt').read().splitlines()]
assert tensor(I17,8)==core
amb=[[[sum(P[m][a][i]*vec[i] for i in range(8)) for a in range(16)] for m,vec in enumerate(tr)] for tr in I17]
assert tensor(A+amb,16)==mm
print('max abs int17',max(abs(x) for tr in I17 for v in tr for x in v),'ambient',max(abs(x) for tr in amb for v in tr for x in v))
print('nonzero TB',sum(1 for a,b,c in product(range(16),repeat=3) if TB[a][b][c]),'core nz',sum(1 for i,j,k in product(range(8),repeat=3) if core[i][j][k]))
def L(x):
    if isinstance(x,list): return '[' + ', '.join(L(y) for y in x) + ']'
    return str(x)
out=[]
out.append('/-! Integer data transcribed from the source package. Every fact about it is checked in Lean. -/\n')
out.append('namespace TcoreRank.Data\n')
def deflist(name,doc,val,ty):
    out.append(f'/-- {doc} -/\ndef {name} : {ty} :=\n  {L(val)}\n')
deflist('termsA','The 32 integral products: first, second and third factor of each, of length 16.',A,'List (List (List Int))')
deflist('rowsSel','Selected ambient rows for the three modes.',rows,'List (List Nat)')
deflist('embed','The three integer embeddings, each a 16 × 8 matrix.',P,'List (List (List Int))')
deflist('coreTable','The 8 × 8 × 8 core tensor, indexed `[i][j][k]`.',core,'List (List (List Int))')
deflist('int17','The 17 integer products for the core.',I17,'List (List (List Int))')
deflist('dyadic16','Sixteen integer products whose sum is four times the core.',D16,'List (List (List Int))')
deflist('ambient16','Sixteen integer products whose sum is four times the ambient remainder.',Bint,'List (List (List Int))')
out.append('end TcoreRank.Data\n')
open('Data.lean','w').write('\n'.join(out))
json.dump({'TB':TB},open('tb.json','w'))
