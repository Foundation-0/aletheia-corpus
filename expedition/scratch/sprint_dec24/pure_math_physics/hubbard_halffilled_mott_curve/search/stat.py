import sys;sys.path.insert(0,'search')
from prune3 import *
def use_(tag):
    p=sf_load(tag);s=pickle.load(open(TMP+'/'+tag+'.sol','rb'));use={'m':{},'t':{}}
    for (sec,ir,c,nn),X,B,k in zip(p.d['blocks'],s['X'],p.B,p.K):
        kd='mmzt'[sec];M=np.asarray(B@s['y']).reshape(k,k);w=2 if ir=='E' else 1
        for a,i in enumerate(c): o=orb(p.d['seeds'][i],kd);use[kd][o]=use[kd].get(o,0)+w*X[a,a]*M[a,a]
    T=sum(sum(u.values()) for u in use.values());return {k:{o:v/T for o,v in u.items()} for k,u in use.items()}
def typ(o,k):
    D,r=o
    if k=='t': return 't%d'%len(D)
    if not D: return 'c r2=%d'%(r[0]**2+r[1]**2)
    S={x for ab in D for x in ab}|{r}
    return '%dp %ds diam%d'%(len(D),len(S),max(e2(a,b) for a in S for b in S)) if len(D)>1 else ('n_x c_x' if len(S)==1 else '1p %ds %s d%d'%(len(S),'nxcy' if D[0][0]==D[0][1] else 'hop' if D[0][1]==r or D[0][0]==r else '3', max(e2(a,b) for a in S for b in S)))
for tag in sys.argv[1:]:
    u=use_(tag);g={}
    for k in 'mt':
        for o,v in u[k].items(): g.setdefault(typ(o,k),[]).append(v)
    print(tag,{x:sum(1 for k in 'mt' for v in u[k].values() if v<x) for x in (3e-5,6e-5,1e-4,2e-4,4e-4)},len(u['m']),len(u['t']))
    for k,v in sorted(g.items(),key=lambda z:-sum(z[1])): print('  %-22s n %3d sum %.4f max %.4f med %.5f'%(k,len(v),sum(v),max(v),sorted(v)[len(v)//2]))
