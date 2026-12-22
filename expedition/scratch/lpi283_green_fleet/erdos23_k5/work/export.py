import sys;sys.path.insert(0,'..')
from face121 import *
import verify_erdos23_k5_4col as V, json
from fractions import Fraction as Q
def freeidx(l,f):
    F=np.array([l.cutcol(b,chi_rule(l,b),2,f) for b in l.types]).T;A,keys=l.stat(3,f);F=np.hstack([F,A])
    G=F/np.maximum(np.abs(F).max(0),1e-300);_,R,piv=qr(G,mode='economic',pivoting=True);d=np.abs(np.diag(R));ix=sorted(piv[:int((d>1e-9*d[0]).sum())])
    nt=len(l.types);o=[]
    for i in ix:
        if i<nt:o.append(('mincut',tkey(l,l.types[i])))
        else:
            k=keys[i-nt];o.append(('stat',(k//25,k//5%5,k%5)))
    return o
def tkey(l,b):
    g,q=l.typ(b);return (int(q[0]^q[1]),int(g[0][1]))
def fmap(l,b,bad):
    """perm: verifier flag index for each solver flag"""
    if l.info[b][1]==1:
        fl=V.point_flags(tkey(l,b)[1],bad);return [fl.index((x[0],)+x[1]) for x in l.pats(b)]
    fl=V.pair_flags();return [fl.index(tuple(sorted(((c//10)&1,(c//5)&1)))+(c%5,)) for c in l.flags[b]]
def build(l,bound,cuts,lam,free,g,Rs,Qs,den):
    """Rs integer matrices, lam,g ints, Qs integer lower"""
    bad=V.rules();c=dict(points=4,colours=5,odd_girth=11,bound=bound,den=den,cuts=[],mincut=[],stationarity=[],blocks=[])
    fm=[fmap(l,b,bad) for b in range(l.nb)]
    for (b,k),v in zip(cuts,lam):
        if v:
            s=[0]*len(k)
            for i,x in enumerate(k):s[fm[b][i]]=int(x)
            c['cuts'].append([int(v),list(tkey(l,b)),s])
    for (w,k),v in zip(free,g):c['mincut' if w=='mincut' else 'stationarity'].append([[int(x) for x in k],int(v)])
    for b in range(l.nb):
        R=[None]*l.info[b][3]
        for i,r in enumerate(Rs[b]):R[fm[b][i]]=[int(x) for x in r]
        c['blocks'].append(dict(type='pair' if l.info[b][1]==2 else list(tkey(l,b)),R=R,P=[[int(Qs[b][i][j]) for j in range(i+1)] for i in range(len(Qs[b]))]))
    return c
