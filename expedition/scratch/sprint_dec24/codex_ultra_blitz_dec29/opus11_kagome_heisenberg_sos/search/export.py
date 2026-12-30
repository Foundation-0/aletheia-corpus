import sys,pickle,json,gzip,numpy as np
from fractions import Fraction as F
import scipy.linalg as sl
W=pickle.load(open(sys.argv[1],'rb'));out=sys.argv[2];margin=float(sys.argv[3]);sc=48
C=W['C'];pos={x:i for i,x in enumerate(C)};b=F(W['b']).limit_denominator(1000)
NN={(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
bonds=[(i,j) for i in range(len(C)) for j in range(i+1,len(C)) if (C[j][0]-C[i][0],C[j][1]-C[i][1]) in NN]
w=[F(round(x*2**40),2**40) for x in W['w']];w[0]+=2-sum(w)
def tri(M,s=0):
    M=(M+M.T)/2;return [round(float(M[i,j])*2**sc) for i in range(len(M)) for j in range(i+1)]
L={}
top=max(sl.eigvalsh(M)[-1] for M in W['L'].values())
for r,M in W['L'].items():
    l,v=sl.eigh(M);L[str(r)]=tri((v*(l-top-.72))@v.T)
keep=[(o,Z) for o,Z in zip(W['ov'],W['Z']) if max(abs(z).max() for z in Z.values())>0]
c=dict(sites=C,b=[b.numerator,b.denominator],e=[int(np.floor((W['bound']-margin)*10**7)),10**7],scale=sc,bonds=bonds,weights=[[x.numerator,x.denominator] for x in w],
 overlaps=[dict(p=[pos[x] for x in o[0]],q=[pos[x] for x in o[1]],Z={str(r):tri(z) for r,z in Z.items()}) for o,Z in keep],L=L)
with gzip.open(out,'wt',9) as f:json.dump(c,f,separators=(',',':'))
print('exported e',c['e'],'float',W['bound'],'top',top)
