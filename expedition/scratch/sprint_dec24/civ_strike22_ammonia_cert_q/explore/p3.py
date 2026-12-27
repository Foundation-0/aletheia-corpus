import sys;src=open('../explore/p1.py').read().split("J=[]\n")[0];exec(src)
FULL=C(1,1,'.2',None,375)
def seq(z):
    _,tag,cell,stages,up,lowT=z
    t0=time.time();p=P(*cell);LOW=C('.2','.5',0,None,lowT)
    mid={k:((v[0]+v[1])/2,)*2 for k,v in p.items()}
    Bf=find_invariant(Field(FULL,p),[(v,v) for v in newton(Field(FULL,mid),(496,466,150))])
    Bl=find_invariant(Field(LOW,p),[(490*TS,490*TS),(445*TS,445*TS),(200*TS,200*TS)])
    if not Bf or not Bl: return tag,cell[0][0],cell[1][0],'nobox',bool(Bf),bool(Bl)
    b,t=(Bl,Bf) if up else (Bf,Bl)
    mx=0;mn=999;ns=0;ts=[]
    for c,T in stages+[(FULL if up else LOW,350)]:
        last=T==350
        st=(lambda B:inside(B,t)) if last else ((lambda B:B[2][0]>199*TS) if T=='P' else (lambda B:False))
        hs,n,ok=tube(Field(c,p),b,Fr(150 if T=='P' else T),st)
        b=n[-1];ns+=len(hs);ts.append(float(sum(hs)));mx=max(mx,max(x[0][1] for x in n),max(x[1][1] for x in n));mn=min(mn*(1 if mn>9999 else TS),min(min(x[0][0],x[1][0]) for x in n))
        if mx>560*TS:break
    return tag,cell[0][0],cell[1][0],ok,ns,ts,'max',round(mx/TS,1),'min',round(mn/TS,1),sh(b),sh(t),round(time.time()-t0,1)
def sc(z):
    _,tag,p,c0,seed,c1,T,mode=z;t0=time.time()
    try:
        F=Field(c0,p);x=newton(F,seed);A=jac_inv(F,x)
        mir=[r for r in (128,512) if miranda(F,x,A,[r,r,r],10)]
        box=[(v-16,v+16) for v in x];hold=0
        if mode!='base':
            hs,n,_=tube(F,box,Fr(30));box=n[-1];hold=round((box[0][1]-box[0][0])/TS,2)
        stop=dead
        if mode=='rec':
            Bf=find_invariant(Field(c1,p),[(v,v) for v in newton(Field(c1,p),(496,466,160))]);stop=lambda B:inside(B,Bf)
        hs,n,ok=tube(Field(c1,p),box,Fr(T),stop)
        return tag,[round(v/TS,1) for v in x],'mir',mir,'hold',hold,'steps',len(hs),'t',round(float(sum(hs))),ok,sh(n[-1]),'maxT1',round(max(b[0][1] for b in n)/TS,1),round(time.time()-t0,1)
    except Exception as e: return tag,repr(e)
cells=[(a,i,f) for a in (('.6','.7'),('.9','1')) for i in (('.05','.06'),('.1','.11')) for f in (('.95','.975'),)]
c_=lambda L,r,q,T:C(L,r,q,None,T)
D={'D1':[], 'D2':[(c_('.5','.4',0,365),'P')],'D3':[(c_('.7','.5','.1',365),'P')],'D4':[(c_('1','.6','.2',370),'P')],'D5':[(c_('1','.5','.2',365),'P')]}
U={'U1':[], 'U2':[(c_('.6',1,'.05',375),20)],'U3':[(c_('.5','.8','.05',375),20),(c_('.8',1,'.1',375),20)],'U4':[(c_('1',1,0,375),5),(c_('1',1,'.1',375),10)]}
J=[('s',k,c,v,False,370) for k,v in D.items() for c in cells]+[('s',k,c,v,True,370) for k,v in U.items() for c in cells]
for b,L0 in (('.09','.6'),('.09','.5'),('.1','.6'),('.1','.5'),('.1','.7')):
    p=P('.4','.11',1);J.append(('x',f'1a b{b} L{L0}',p,C(L0,1,'.25',b),(470,413,167),C(1,1,'.25',b),250,'d'))
for b,L0 in (('.09','.6'),('.09','.7')):
    p=P('.4','.08',1)
    for q in ('.25','.3','.35','.4'): J.append(('x',f'1b b{b} L{L0} q{q}',p,C(L0,1,'.25',b),(470,413,157),C(1,1,q,b),250,'d'))
    for q in ('.2','.1'):J.append(('x',f'1b coord {L0} {q}',p,C(L0,1,'.25',b),(470,413,157),C(1,1,q,None,375),250,'rec'))
p=P('.6','.11','.95')
for b in ('.08','.09','.1','.11'):
  for L in ('.4','.45','.5','.55','.6'): J.append(('x',f'base b{b} {L}',p,C(1,1,'.25',b),(468,425,165),C(L,1,'.25',b),500,'base'))
def go(z): return seq(z) if z[0]=='s' else sc(z)
if __name__=='__main__':
    with Pool(15) as q:
        for r in q.imap(go,J): print(*r)
