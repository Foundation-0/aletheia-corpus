import sys;src=open('../explore/p1.py').read().split("J=[]\n")[0];exec(src)
sys.path.insert(0,'../explore');import m;m.U1,m.U2=.024,.036;m.KV=.05
def fl(z):
    _,a,i,b,L0=z
    M=m.Mod(S=2.,a=a,i=i)
    c=lambda L,q:(lambda t:(L,L,q,dict(b=b)))
    x,_=M.run([475,435,150],c(L0,.25),700,h=.2); y,tr=M.run(x,c(L0,.25),150,h=.2)
    amp=max(r[1] for r in tr)-min(r[1] for r in tr)
    f,_=M.run([480,440,150],c(1.,.25),700,h=.2);_,tr=M.run(f,c(1.,.25),150,h=.2)
    ampf=max(r[1] for r in tr)-min(r[1] for r in tr)
    if y[0]<380 or f[0]<380 or amp>1 or ampf>1: return None
    r=[]
    for q in (.25,.3,.35,.4):
        w,tr=M.run(y,c(1.,q),200,h=.1); r.append((q,round(w[0]),round(min(v[2] for v in tr)),round(max(v[1] for v in tr))))
    return z[1:],[round(v) for v in y],[round(v) for v in f],r
def cs(z):
    _,cell,r,T,q,L=z
    p=P(*cell)
    try: B=find_invariant(Field(C(L,r,q,None,T),p),[(500*TS,500*TS),(462*TS,462*TS),(195*TS,195*TS)],iters=120)
    except Exception: B=None
    return (L,r,T,q),B and sh(B)
cells=[(a,i,f) for a in (('.6','.7'),('.9','1')) for i in (('.05','.06'),('.1','.11')) for f in (('.95','.975'),)]
J=[('f',a,i,b,L) for a in (.3,.4,.6,1.) for i in (.08,.11) for b in (.09,.11,.13,.15) for L in (.6,.7,.8)]
J2=[('c',c,r,T,q,L) for L,rs in (('.2',('.5','.55','.6')),('.22',('.6','.65')),('.25',('.65','.7'))) for r in rs for T in (365,380,395) for q in ('0','.1') for c in cells]
def go(z): return fl(z) if z[0]=='f' else cs(z)
if __name__=='__main__':
    with Pool(15) as q: R=q.map(go,J+J2,chunksize=2)
    for r in R[:len(J)]:
        if r and any(v[1]<380 for v in r[3]): print(*r)
    d={}
    for k,B in R[len(J):]: d.setdefault(k,[]).append(B)
    for k,v in d.items():
        if all(v): print(k,max(b[0][1] for b in v),max(b[1][1] for b in v),min(b[0][0] for b in v),min(b[1][0] for b in v),'P',[b[2] for b in v],'w',[round(b[0][1]-b[0][0],1) for b in v])
