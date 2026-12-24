import sys
from flag5 import *
from collections import defaultdict
def data(c5=True, reps3=None):
    H=structures(c5)
    T3=reps3
    pats={t:patterns(t,c5) for t in T3}
    pid={t:{p:i for i,p in enumerate(pats[t])} for t in T3}
    # 1-type flags: colour pair (sorted) and between
    one={}
    rows=[]
    for g in H:
        a=mat(g,5)
        W={t:defaultdict(int) for t in T3}; M={t:defaultdict(int) for t in T3}; M1=defaultdict(int); ind=defaultdict(int); c5n=0
        for p in P5:
            t=lab(a,p[:3])
            if t in pid:
                x,y=p[3],p[4]
                i=pid[t][tuple(a[x][p[k]] for k in range(3))]; j=pid[t][tuple(a[y][p[k]] for k in range(3))]
                ind[t]+=1; M[t][i,j]+=1
                if a[x][y]==1: W[t][i,j]+=1
            r=p[0]
            f1=(min(a[r][p[1]],a[r][p[2]]),max(a[r][p[1]],a[r][p[2]]),a[p[1]][p[2]])
            f2=(min(a[r][p[3]],a[r][p[4]]),max(a[r][p[3]],a[r][p[4]]),a[p[3]][p[4]])
            for f in (f1,f2): one.setdefault(f,len(one))
            M1[one[f1],one[f2]]+=1
            if all(a[p[k]][p[(k+1)%5]]==1 for k in range(5)): c5n+=1
        rows.append(dict(g=g,W=W,M=M,M1=M1,ind=ind,c5=c5n))
    return H,pats,pid,one,rows
