# scratch-only float cross-check; two-state (T,E) form, written from the equations, not the engine
import json,random,multiprocessing as mp
from fractions import Fraction as F
B={k:json.load(open(f'deliverable/certs/cert{k}.json'))['body'] for k in (1,2,3,4)}
N=2**20
def plant(d,**o):
    p={k:([[float(F(x)) for x in b] for b in v] if k=='banks' else float(F(v))) for k,v in d.items()}; p.update(o); return p
def rhs(p,t,T,E):
    Q=p['eta']*p['P0']*.0622*((t+10)**-.2-(t+10+63072000)**-.2)
    dT0=p['Tsat']-p['Tp0']; s=p['M1']*p['cpw']*dT0; mk=p['Mmk']*(p['hfg']+p['cpw']*dT0)
    Tp=min(p['Tsat'],p['Tp0']+E/(p['M1']*p['cpw'])); M=p['M1']-max(0,E-s-mk)/p['hfg']; z=max(M,0)/p['mu']
    w=[(max(0,min(z,b)-a)/(b-a)*f,(a+max(a,min(z,b)))/2) for a,b,f in p['banks']]
    a=sum(x for x,_ in w); H=(sum(x*y for x,y in w)/a if a>0 else min(b[0] for b in p['banks']))-p['zcore']
    m=(p['beta']*p['rho0']*p['g']*H*Q/(p['K']*p['cpp']))**(1/3)
    c=min(p['c0']+p['cdot']*t,p['cvent'])
    UA=p['Ahx']*(1-c)*(a+p['eps']*(1-a))/(1/(p['href']*(m/p['mref'])**.8)+p['Rfix']+p['Rf']+p['rg']*c/(1-c))
    q=UA*(T-Tp); return (Q-q)/p['C'],q,T+Q/(2*m*p['cpp'])
def run(p,grid,lo,up):
    T,E=p['Tinit'],0.; worst=9e9; hot=0
    for k in range(len(grid)-1):
        if k+1>=len(lo) and (up is None or k+1>=len(up)): break
        n=max(1,(grid[k+1]-grid[k])//60); h=(grid[k+1]-grid[k])/n; t=grid[k]
        for _ in range(n):
            a=rhs(p,t,T,E);b=rhs(p,t+h/2,T+h/2*a[0],E+h/2*a[1]);c=rhs(p,t+h/2,T+h/2*b[0],E+h/2*b[1]);d=rhs(p,t+h,T+h*c[0],E+h*c[1])
            T+=h/6*(a[0]+2*b[0]+2*c[0]+d[0]);E+=h/6*(a[1]+2*b[1]+2*c[1]+d[1]);t+=h
        worst=min(worst,T-lo[k+1]/N,9e9 if up is None else up[k+1]/N-T); hot=max(hot,rhs(p,t,T,E)[2])
    return worst,hot
def job(j):
    kind,i=j
    if kind=='c1': 
        b=B[1]; p=plant(b['plant']); return j,run(p,b['grid'],b['exact_safe']['lower'],b['exact_safe']['upper']),run(p,b['grid'],b['exact_violation']['lower'],None)
    if kind=='c4': b=B[4]; return j,run(plant(b['plant']),b['grid'],b['upgrade']['lower'],b['upgrade']['upper'])
    if kind=='c2':
        c=B[2]['cliffs'][i]; r=[j]
        for s in ('safe','bad'): r.append(run(plant(dict(B[2]['plant'],**{**c['overrides'],c['key']:c[s+'_value']})),c['grid'],c[s]['lower'],c[s].get('upper')))
        return tuple(r)
    b=B[3]; c=b['cells'][i]; R=random.Random(i); u=[R.random() for _ in range(3)]; f=[(k+x)/4 for k,x in zip(c['index'],u)]
    o=dict(eta=.9+.2*f[0],Tp0=20+25*f[2],Rf=.05+.15*f[1],c0=.02+.04*f[1])
    return j,run(plant(b['upgrade_plant'],**o),b['grid'],c['upgrade']['lower'],c['upgrade']['upper']),run(plant(b['baseline_plant'],**o),b['grid'],c['baseline']['lower'],None)
if __name__=='__main__':
    jobs=[('c1',0),('c4',0)]+[('c2',i) for i in range(3)]+[('c3',i) for i in range(64)]
    bad=0
    with mp.get_context('fork').Pool(8) as P:
        for r in P.imap(job,jobs,1):
            for x in r[1:]:
                if x[0]<-1e-5: bad+=1; print('OUTSIDE',r)
            if r[0][0]!='c3' or r[0][1]%21==0: print(r[0],[tuple(round(v,5) for v in x) for x in r[1:]])
    print('jobs',len(jobs),'escapes',bad)
