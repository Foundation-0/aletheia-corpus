import sys;exec(open('../explore/inv.py').read().split("jobs=[]")[0]); import m; m.KV=.05
F_=lambda *v:[Fr(str(u)) for u in v]
def alive(ctl,p):
    x=st(ctl,p); return x[0]>380, x
def fold(z):
    kind,a,L,r,b,q=z
    L_,r_,b_,q_=F_(L,r,b,q)
    ctl=dict(L=L_,m=L_*r_,q=q_,b=b_)
    def par(k): return dict(a=(Fr(str(a)),)*2,i=(Fr(8,100),)*2,phi=(Fr(k,1024),)*2)
    def box(k):
        ok,x=alive(ctl,par(k))
        if not ok: return None
        try: return find_invariant(Field(ctl,par(k)),[(int(v*TS),int(v*TS)) for v in x])
        except Exception: return None
    lo,hi=850,1024
    if not alive(ctl,par(hi))[0]: return z,'dead at 1'
    while hi-lo>1:
        c=(lo+hi)//2
        if alive(ctl,par(c))[0]: hi=c
        else: lo=c
    f=hi
    for d in (0,1,2,3,4,6,10,20,40):
        if f+d<=1024:
            B=box(f+d)
            if B: return z,'fold',f,'box at +',d,[(round(a/TS,1),round(b/TS,1)) for a,b in B]
    return z,'fold',f,'nobox',[round(v) for v in alive(ctl,par(f))[1]]
J1=[('f',a,L,r,b,q) for a in (.3,.6,1) for L in (.6,1) for r in (.7,.8) for b in (.08,.16,.22) for q in (.25,)]
J1+=[('f',a,L,.7,b,.1) for a in (.3,.6,1) for L in (.4,1) for b in (.1,.2)]
J2=[]
for n,p in (('A',P((.6,.65),(.095,.11),(.95,1))),('B',P((.6,.65),(.05,.065),(.95,1))),('C',P((.9,1),(.05,.065),(.95,1))),('D',P((.9,1),(.095,.11),(.95,1)))):
  for r in (.65,.7,.75,.8,.9):
    for Ts in (380,390,400,410):
      m_=F_(round(.2*r,4))[0]
      J2.append((dict(L=Fr(1,5),m=m_,q=Fr(0),Tset=Fr(Ts),dT=Fr(1,2)),p,f'{n} r{r} T{Ts}'))
def go(z): return fold(z) if z[0]=='f' else job(z)
if __name__=='__main__':
    with Pool(15) as p: R=p.map(go,J2+J1,chunksize=1)
    print('cells L=.2')
    ok={}
    for r in R[:len(J2)]:
        if r[2]: ok.setdefault(r[0][2:],[]).append((r[0][0],r[2][0],r[2][1],r[2][2]))
    for k,v in ok.items():
        if len(v)>=3: print(k,v)
    for r in R[len(J2):]: print(*r)
