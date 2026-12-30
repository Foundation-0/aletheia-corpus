#!/usr/bin/env python3
"""Door 18 certificate replay. No network, sibling sources or numerical libraries."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import lcm, prod
from pathlib import Path
from runpy import run_path
import json

ROOT=Path(__file__).resolve().parent
LINES=((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,6,4),(2,6,3),(2,5,4))
LENGTHS=dict(F21=21,F24=24,F29=29,O26=26,O29=29,Z22=22,M222=7,M223=11,M233=15,M333=23)


def require(ok,reason):
    if not ok:
        raise ArithmeticError(reason)


def load(name):
    return run_path(str(ROOT/(name+".py")))


def unit(n,i):
    return tuple(int(j==i) for j in range(n))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def times(a,x):
    return tuple(a*b for b in x)


def cross(x,y):
    z=[0]*7
    for i,j,k in LINES:
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            z[c]+=x[a]*y[b]-x[b]*y[a]
    return tuple(z)


def octonion(x,y):
    a,b=x[0],y[0]
    u,v=x[1:],y[1:]
    return (a*b-dot(u,v),)+plus(plus(times(a,v),times(b,u)),cross(u,v))


def wedge(x,y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i,j in ((1,2),(2,0),(0,1)))


def zorn(x,y):
    a,b=x[:2]
    c,d=y[:2]
    u,v=x[2::2],x[3::2]
    w,z=y[2::2],y[3::2]
    out=plus(plus(times(a,w),times(d,u)),times(-1,wedge(v,z)))
    low=plus(plus(times(c,v),times(b,z)),wedge(u,w))
    return (a*c+dot(u,z),b*d+dot(v,w))+tuple(h for pair in zip(out,low) for h in pair)


def matrix(n,m,p,x,y):
    return tuple(sum(x[i*m+j]*y[j*p+k] for j in range(m))
                 for i,k in product(range(n),range(p)))


def target(key):
    if key[0]=='M':
        n,m,p=map(int,key[1:])
        return (n*m,m*p,n*p),lambda x,y:matrix(n,m,p,x,y)
    d,f={'F':(7,cross),'O':(8,octonion),'Z':(8,zorn)}[key[0]]
    return (d,d,d),f


def brent(key,L,r):
    (a,b,c),f=target(key)
    require(len(L)==r,key+" length")
    for row in L:
        require(len(row)==4 and type(row[0]) is int and row[0]>0,key+" divisor")
        require(tuple(map(len,row[1:]))==(a,b,c),key+" shape")
        for v in row[1:]:
            require(any(v) and all(type(x) is int for x in v),key+" nonzero integer column")
    H=max(abs(x) for row in L for v in row[1:] for x in v)
    D=lcm(*(row[0] for row in L))
    if key not in ("F21","O26") and not (key=="M222" and r==8):
        require(D==H==1,key+" ternary")
    if key=='F21':
        require(all(row[0]==8 for row in L),"F21 divisor")
    for i,j in product(range(a),range(b)):
        exact=f(unit(a,i),unit(b,j))
        require(len(exact)==c,"codomain")
        for k in range(c):
            s=sum((D//d)*u[i]*v[j]*w[k] for d,u,v,w in L)
            require(s==D*exact[k],(key,i,j,k,s,D*exact[k]))
            if D==1:
                require(sum((u[i]&v[j]&w[k]&1) for _,u,v,w in L)%2==exact[k]%2,"binary")
    nz=sum(bool(x) for row in L for v in row[1:] for x in v)
    print("Brent",key,r,a*b*c,"LCM",D,"height",H,"nnz",nz)
    return a*b*c


def cost_tests(D):
    # A single forbidden coefficient cancels integrally and modulo two.
    L=D['M222']
    vals=[a[0]*b[0]*c[3] for _,a,b,c in L]
    require(vals==[1,0,0,0,0,-1,0],"Strassen witness")
    valid=[]
    for case in ('M222','M223','M233','M333'):
        (a,b,c),f=target(case)
        supp=[(i,j,k) for i,j in product(range(a),range(b))
              for k,x in enumerate(f(unit(a,i),unit(b,j))) if x]
        require(len(supp)==prod(map(int,case[1:])),"support count")
        for u,v in combinations(supp,2):
            require(sum(i==j for i,j in zip(u,v))<=1,"nonsingleton rectangle")
        valid.append(len(supp))
    require(valid==[8,12,18,27],"classical counts")
    # Metric of Door 11 in twentieths, ordered A0 A1 A2 B0 B1 B2.
    cuts=[(10,{3,4,5}),(2,{2,5}),(3,{1,2,5}),(3,{2,4,5}),(2,{1,2,4,5})]
    def d(i,j):
        return Q(sum(w for w,S in cuts if (i in S)!=(j in S)),20)
    for i,j,k in product(range(6),repeat=3):
        require(0<=d(i,j)==d(j,i)<=d(i,k)+d(k,j) and not d(i,i),"pseudometric")
    def C(i,j):return d(i,j+3)
    require(C(0,2)+C(2,0)==2 and C(0,0)+C(2,2)==1,"budgets")
    for i,j in product(range(3),repeat=2):
        require(d(0,i)+d(i,2)+d(3,j+3)+d(j+3,5)<=1 and Q(1,2)<=C(i,j)<=1,"broken")
    mass=curv=0
    t=Q(2,5)
    rho=Q(6,2)
    for i,j in product(range(2),repeat=2):
        h=min(C(i,j),C(i+1,j+1))
        m=C(i+1,j)+C(i,j+1)-C(i,j)-C(i+1,j+1)
        a,b=d(i,i+1),d(3+j,4+j)
        require(max(a,b)<=Q(1,2) and max(a+abs(C(i,j)-C(i+1,j+1)),b)<=rho*h,"local")
        require(m==t*h,"cap equality")
        mass+=h
        curv+=m
    require(mass==Q(5,2) and curv==1 and 4*t>=Q(8,7) and t>=Q(2,63)*rho**2,"tariff")
    # Graph tensor cuts of the MMT triangle. The strongest single mode is attained.
    for n,m,p in ((2,2,2),(2,2,3),(2,3,3),(3,3,3)):
        for u,v,w in product(range(2),repeat=3):
            r=n**(u!=w)*m**(u!=v)*p**(v!=w)
            require(r in {1,n*m,m*p,p*n} and r<=max(n*m,m*p,p*n),"MM cut")
    print("Strassen forbidden cell",vals,"union",valid,"CUT6",mass,curv,t)


def bridge14():
    def embed(v):
        x,y,z,h,u,w,t=v
        return h,-h,2*x,-u,y,-2*w,z,-2*t
    alt={}
    for line,f in (((0,1,2),1),((4,5,6),2),((0,3,4),1),((1,3,5),1),((2,3,6),1)):
        for i,j,k in (line,line[1:]+line[:1],line[2:]+line[:2]):
            alt[i,j,k]=f
            alt[j,i,k]=-f
    for i,j,k in product(range(7),repeat=3):
        a,b,c=(embed(unit(7,h)) for h in (i,j,k))
        require(sum(zorn(zorn(a,b),c)[:2])==2*alt.get((i,j,k),0),"Door14")
    print("Door14 pullback 343")


def composition():
    for f,n in ((cross,7),(octonion,8),(zorn,8)):
        E=[unit(n,i) for i in range(n)]
        def norm(x):
            return x[0]*x[1]-dot(x[2::2],x[3::2]) if f==zorn else dot(x,x)
        grid=E+[plus(a,b) for a,b in combinations(E,2)]
        for x,y in product(grid,repeat=2):
            require(norm(f(x,y))==norm(x)*norm(y)-(dot(x,y)**2 if f==cross else 0),"composition")
            if f==cross:
                require(cross(x,cross(x,y))==plus(times(dot(x,y),x),times(-dot(x,x),y)),"double cross")
    print("composition polarization grids 28 36 36")


def koszul():
    # Seven slices of Zorn, exterior degree three. Rank mod 101 lower bounds rational rank.
    E=[unit(8,i) for i in range(8)]
    X=[plus(E[0],E[1])]+E[2:]
    r=list(combinations(range(7),4))
    piv={}
    for S,j in product(combinations(range(7),3),range(8)):
        col={}
        for k in range(7):
            if k in S:continue
            idx=r.index(tuple(sorted(S+(k,))))
            for h,a in enumerate(zorn(X[k],E[j])):
                if a:col[8*idx+h]=(a*(-1)**sum(i<k for i in S))%101
        while col:
            i=min(col)
            q=col[i]
            if i not in piv:
                piv[i]={j:v*pow(q,-1,101)%101 for j,v in col.items()}
                break
            for j,v in piv[i].items():
                w=(col.get(j,0)-q*v)%101
                if w:col[j]=w
                else:col.pop(j,None)
    print("Zorn Koszul",len(piv),20,(len(piv)+19)//20)
    return len(piv)


def fano(D):
    F=load("fano21")
    E=[unit(7,i) for i in range(7)]
    for a,b in product(E,repeat=2):
        require(F['cross'](a,b)==cross(a,b),"Door16 kernel")
    a=tuple(Q(i-6,5) for i in range(14))
    b=tuple(Q(i*i-11,3) for i in range(14))
    require(F['cross'](a,b)==cross(a[:7],b[:7])+cross(a[7:],b[7:]),"blocked Q")
    for i in range(7):
        for j in range(3):
            row=D["F21"][3*i+j]
            for k in range(3):
                require(row[1+k]==[F["forward"](e)[(j+k)%3][i] for e in E],"schedule columns")
    # Representatives of the two symmetric schemes, including direct orbit membership.
    P=(0,1,3,2,5,6,4)
    for name in ("F21","F29"):
        L=D[name]
        for i,j in product(range(7),range(3)):
            for k in range(3):
                v=L[i*3+j][1+k]
                w=L[0][1+(k+j)%3]
                require(all(v[P[(p+i)%7]]==w[P[p]] for p in range(7)),"orbit generator")
    require(D['F29'][21:]==[[1]+[list(times(-1,e))]*3 for e in E]+[[1]+[[1]*7]*3],"cube terms")
    # Automorphisms by the seven positive lines. Counting includes all signs.
    table={(i,j,k):dot(cross(E[i],E[j]),E[k]) for i,j,k in permutations(range(7),3)}
    perms=aut=0
    for p in permutations(range(7)):
        vals=[table[p[i],p[j],p[k]] for i,j,k in LINES]
        if not all(vals):continue
        perms+=1
        aut+=sum(all(s[i]*s[j]*s[k]==v for (i,j,k),v in zip(LINES,vals))
                 for s in product((1,-1),repeat=7))
    require((perms,aut)==(168,1344),"signed automorphisms")
    print("Door16 49 basis pairs and two rational blocks, Fano group",perms,aut)


def main():
    raw=(ROOT/"schemes.json").read_bytes()
    D=json.loads(raw)
    require(set(D)==set(LENGTHS),"inventory")
    print("schemes",sha256(raw).hexdigest())
    n=sum(brent(k,D[k],LENGTHS[k]) for k in sorted(D))
    cost_tests(D)
    fano(D)
    bridge14()
    composition()
    require(koszul()==280,"Koszul full rank")
    load("symmetry")["verify"]()
    trial,(v,d)=load("discover21")["discover"]()
    require(trial==20 and d==8 and v==[x[i] for x in D["F21"][0][1:] for i in (0,1,3,2,5,6,4)],"F21 discovery")
    print("F21 seed 19 trial",trial,"divisor",d)
    G=load("gram")
    for L in G["support_test"]():
        n+=brent("M222",L,8)
    for L in G["verify"]():
        n+=brent("M444",[[1,*row] for row in L],64)
    S=load("search")
    S["replay"](D)
    S["benchmark"](D)
    print("PASS",n,"entries including both Gram controls")


if __name__=="__main__":
    main()
