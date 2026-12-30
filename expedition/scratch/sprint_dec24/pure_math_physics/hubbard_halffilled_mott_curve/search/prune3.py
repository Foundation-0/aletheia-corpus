"""rank D4 orbits of both seed kinds by use over solutions; prune3.py out nF,nT[;nF,nT..] tag1 tag2 .. ; p<=2 pairs only"""
import sys;from fam2 import *
from collections import Counter
f=lambda g,a:(g[0]*a[0]+g[1]*a[1],g[2]*a[0]+g[3]*a[1])
def orb(sd,k):
    D,r=sd;S=(lambda z:tuple(sorted(z))) if k=='m' else (lambda z:(z[0],)+tuple(sorted(z[1:])))
    return min((S([(f(g,a),f(g,b)) for a,b in D]),f(g,r)) for g in G4)
def main(out,ns,tags):
    tot={'m':{},'t':{}}
    for tag in tags:
        p=sf_load(tag);s=pickle.load(open(TMP+'/'+tag+'.sol','rb'));use={'m':{},'t':{}}
        for (sec,ir,c,nn),X,B,k in zip(p.d['blocks'],s['X'],p.B,p.K):
            kd='mmzt'[sec]
            M=np.asarray(B@s['y']).reshape(k,k);w=2 if ir=='E' else 1
            # use of a column: complementary slackness measure sum_j |X_aj M_ja|, here diag of X weighted by M
            for a,i in enumerate(c): o=orb(p.d['seeds'][i],kd);use[kd][o]=use[kd].get(o,0)+w*X[a,a]*M[a,a]
        T=sum(sum(u.values()) for u in use.values())
        for kd in 'mt':
            for o,v in use[kd].items(): tot[kd][o]=max(tot[kd].get(o,0),v/T)
    r={k:sorted(v,key=lambda o:-v[o]) for k,v in tot.items()};print({k:len(v) for k,v in r.items()})
    kinds=lambda o:'%d/%d'%(2*len(o[0])+1,len({x for ab in o[0] for x in ab}|{o[1]}))
    for n in ns.split(';'):
        a,b=map(int,n.split(','));keep={}
        for kd,m in (('m',a),('t',b)): keep[kd]=sorted({(tuple((f(g,x),f(g,y)) for x,y in o[0]),f(g,o[1])) for o in r[kd][:m] for g in G4});print(n,kd,sorted(Counter(map(kinds,r[kd][:m])).items()),'smallest %.1e'%tot[kd][r[kd][min(m,len(r[kd]))-1]] if m else '')
        pickle.dump(keep,open(f'{TMP}/{out}_{a}_{b}.seeds2','wb'))
    # equal threshold statistics
    al=sorted([v for k in 'mt' for v in tot[k].values()],reverse=True)
    for N in (100,120,140,160,180,200):
        if N<len(al): print('threshold for',N,'%.1e'%al[N-1],{k:sum(1 for v in tot[k].values() if v>=al[N-1]) for k in 'mt'})
if __name__=='__main__': main(sys.argv[1],sys.argv[2],sys.argv[3:])
