import sys, math; sys.path.insert(0,'.')
from verify_erdos23 import *
from math import gcd
from functools import reduce
FW=42; OFF=1<<41
def full(tri):
    n=len(tri); return [[tri[max(i,j)][min(i,j)] for j in range(n)] for i in range(n)]
def gram_exact(P):
    n=len(P); a=[[Q(x) for x in r] for r in P]; ks=[]
    for k in range(n):
        p=a[k][k]; assert p>=0
        if p==0: assert not any(a[k][k:]); continue
        r=[a[k][j] if j>=k else Q(0) for j in range(n)]
        den=reduce(lambda x,y:x*y//gcd(x,y),[x.denominator for x in r],1)
        ri=[int(x*den) for x in r]; g=reduce(gcd,ri); ri=[x//g for x in ri]
        ks.append((Q(g*g,den*den)/p,ri))
        a=[[a[i][j]-r[i]*r[j]/p if min(i,j)>k else a[i][j] for j in range(n)] for i in range(n)]
    c=reduce(lambda x,y:x*y//gcd(x,y),[w.denominator for w,_ in ks],1)
    G=[(int(w*c),ri) for w,ri in ks]
    g=reduce(gcd,[d for d,_ in G]+[c]); return c//g,[(d//g,r) for d,r in G]
def gram_round(P,s):
    n=len(P); L=[[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            v=P[i][j]-sum(L[i][k]*L[j][k] for k in range(j))
            L[i][j]=math.sqrt(v) if i==j else v/L[j][j]
    return 1,[(1,[round(L[i][k]*2**s) for i in range(n)]) for k in range(n)]
def pack(xs,w):
    r=0
    for i,x in enumerate(xs):
        assert 0<=x<(1<<w),(x,w); r|=x<<(w*i)
    return r
def gen(tag,c5,kap,CUTS,BLOCKS,ONE,sh,out):
    """sh None: exact Gram; otherwise replace P by a rounded square (scaled by 4^sh)."""
    sc=1 if sh is None else 4**sh
    B=dict(BLOCKS); types=sorted({t for t in B if t!='one'}|{c[0] for c in CUTS})
    R=[0]*729; CC=[0]*729; T=[OFF,OFF]; names=[]
    def g(P):
        c,G=gram_exact(P) if sh is None else gram_round(P,sh)
        n=len(P)
        P2=[[sum(d*r[i]*r[j] for d,r in G) for j in range(n)] for i in range(n)]
        assert all(x%c==0 for r in P2 for x in r)
        P2=[[x//c for x in r] for r in P2]
        if sh is None: assert P2==P
        return c,G,P2
    def fmtG(G,n):
        o=[]
        for d,r in G:
            b=max(abs(x) for x in r).bit_length()+1
            o.append(f"({hex(d)}, {b}, {hex(pack([x+(1<<(b-1)) for x in r]+[1<<(b-1)],b))})")
        return "["+",\n    ".join(o)+"]"
    for t in types:
        pid=patterns(t,c5); n=len(pid); w=n+1
        if t in B: c,G,P=g(full(B[t]))
        else: c,G,P=1,[],[[0]*n for _ in range(n)]
        P=[r+[0] for r in P]+[[0]*w]
        cuts=[([int(x) for x in s]+[0],lam*sc) for tt,s,lam in CUTS if tt==t]
        Lam=sum(l for _,l in cuts); base=len(T); tc=t[0]+3*t[1]+9*t[2]
        for i in range(27):
            p=(i%3,i//3%3,i//9); k=pid.get(p,n); CC[tc+27*i]=k; R[tc+27*i]=base+2*w*k
        for i in range(w):
            for j in range(w):
                x=P[i][j]-8*Lam+OFF
                T+= [x, x+kap*sum(l*(s[i]*s[j]+(2-s[i])*(2-s[j])) for s,l in cuts)]
        nm=f"blk{tag}{''.join(map(str,t))}"; names.append(nm)
        cs=", ".join(f"({l}, {hex(pack(s,2))})" for s,l in cuts)
        out.append(f"def {nm} : Blk := ⟨{tc}, {base}, {w}, {hex(c)},\n   {fmtG(G,n)},\n   [{cs}]⟩")
    c,G,P=g(full(B['one'])); n=len(ONE); w=n+1; oid={k:i for i,k in enumerate(ONE)}
    P=[r+[0] for r in P]+[[0]*w]
    Oi=[oid.get((min(k%3,k//3%3),max(k%3,k//3%3),k//9),n) for k in range(27)]
    out.append(f"def one{tag} : Blk := ⟨0, 0, {w}, {hex(c)},\n   {fmtG(G,n)}, []⟩")
    T1=[P[i][j]+OFF for i in range(w) for j in range(w)]
    for nm,v in [("rowTab",pack(R,16)),("colTab",pack(CC,5)),("valTab",pack(T,FW)),("oneIdx",pack(Oi,5)),("oneVal",pack(T1,FW))]:
        out.append(f"def {nm}{tag} : Nat := {hex(v)}")
    mask=pack([0 if bad(c5,k%3,k//3%3,k//9) else 1 for k in range(27)],1)
    out.append(f"def mask{tag} : Nat := {hex(mask)}")
    out.append(f"def blocks{tag} : List Blk := [{', '.join(names)}]")
    # python check
    mx=None
    f=lambda T,k:T[k]
    for gg in structures(c5):
        a=square(gg,5); tot=0; fives=0
        for p in P5:
            r0,r1,r2,x,y=p; t=a[r0][r1]+3*a[r0][r2]+9*a[r1][r2]
            i=a[x][r0]+3*a[x][r1]+9*a[x][r2]; j=a[y][r0]+3*a[y][r1]+9*a[y][r2]
            tot+=T[R[t+27*i]+2*CC[t+27*j]+a[x][y]%2]-OFF
            tot+=T1[w*Oi[a[r0][r1]+3*a[r0][r2]+9*a[r1][r2]]+Oi[a[r0][x]+3*a[r0][y]+9*a[x][y]]]-OFF
            fives+=all(a[p[k]][p[(k+1)%5]]==1 for k in range(5))
        if not c5: tot+=TAU25*sc*(4-200*fives)
        mx=tot if mx is None else max(mx,tot)
    print(tag,'max row',mx,'fields',len(T),'names',names, 'w1',w)
    return names
if __name__=='__main__':
    for tag,args in (('A',(True,49,CUTS49,BLOCKS49,ONE49,None)),('B',(False,25,CUTS25,BLOCKS25,ONE25,5))):
        out=[]; gen(tag,*args,out); s="\n".join(out)+"\n"
        open(f'work3/data{tag}.lean','w').write(s); print(tag,len(s))
