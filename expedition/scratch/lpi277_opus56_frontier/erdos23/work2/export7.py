import pickle,math,sys
from sharp import *
c=pickle.load(open(sys.argv[1],'rb'))
t=list(TL.values());pid1=data(True,t)[3]
cuts=[(a,''.join(map(str,s)),x) for a,s,x in c['cuts']];bl=[]
for typ,B,Y in c['blocks']:
    k=len(B);n=len(B[0])
    YB=[[sum(Y[a][b]*B[b][j] for b in range(k)) for j in range(n)] for a in range(k)]
    P=[[sum(B[a][i]*YB[a][j] for a in range(k)) for j in range(n)] for i in range(n)]
    bl.append((typ,P))
g=0
for _,P in bl:
    for r in P:
        for x in r: g=math.gcd(g,x)
print('gcd',g,file=sys.stderr)
print('CUTS49 =',cuts)
print('ONE49 =',[k for k,v in sorted(pid1.items(),key=lambda q:q[1])])
print('BLOCKS49 = [')
for typ,P in bl: print(' (%r, %r),'%(typ,[[2*P[i][j] for j in range(i+1)] for i in range(len(P))]))
print(']')
