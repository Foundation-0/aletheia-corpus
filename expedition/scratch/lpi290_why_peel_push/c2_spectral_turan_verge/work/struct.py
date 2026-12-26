import sys,re,math
from itertools import combinations
def load(fn):
    L=open(fn).read().split('\n')
    t=[l for l in L if ' adj ' in l]; 
    l=t[0]
    adj=[int(z) for z in re.search(r'adj ([\d ]+)',l).group(1).split()]
    X=re.search(r'X (.*)',l) or re.search(r'X (.*)',L[L.index(l)+1])
    X=[float(z) for z in X.group(1).split()]
    return adj,X
for fn,d in((sys.argv[1],int(sys.argv[2])),):
    adj,X=load(fn);n=len(adj);x=[X[i*d:i*d+d] for i in range(n)]
    G=[[sum(a*b for a,b in zip(x[i],x[j])) for j in range(n)] for i in range(n)]
    fr=math.sqrt(sum(G[i][j]**2 for i in range(n) for j in range(n)))
    G=[[g/fr for g in r] for r in G]
    E=lambda i,j:adj[i]>>j&1
    key=lambda i:round(G[i][i],5)
    o=sorted(range(n),key=lambda i:(key(i),bin(adj[i]).count('1'),[round(z,4) for z in sorted(G[i])]))
    print(fn,"n",n,"edges",sum(bin(a).count('1') for a in adj)//2)
    print("     "+" ".join("%7d"%a for a in range(n)))
    for a,i in enumerate(o): print("%2d d%d "%(a,bin(adj[i]).count('1'))," ".join(("%7.4f"%G[i][j])+("*" if E(i,j) else ".") for j in o))
    vals=sorted({round(G[i][j]/math.sqrt(G[i][i]*G[j][j]),4) for i in range(n) for j in range(i) if G[i][i]*G[j][j]>1e-12});print("cosines",vals)
    print("nonedges",[(a,b) for a,b in combinations(range(n),2) if not E(o[a],o[b])])
