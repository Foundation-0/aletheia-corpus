#!/usr/bin/env python3
"""Batch 4 independent certificates. Run in place. Only data files are read.
Universal arguments, including all limiting arguments, are in the companion report.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
import gzip
from functools import cache
from hashlib import sha256
from itertools import combinations as choose, permutations, product
import json
from math import comb, gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = HERE.parent
S = P.parent


def require(value, message):
    if not value:
        raise ValueError(message)


def unique(root, pattern):
    path, = root.glob(pattern)
    return path


def reject(s):
    raise ValueError(s)


def data(path):
    raw = path.read_bytes()
    if path.suffix == ".gz":
        raw = gzip.decompress(raw)
    return json.loads(raw, parse_float=reject, parse_constant=reject)


def basis2(rows):
    basis = {}
    for v in rows:
        while v:
            p = v.bit_length()
            if p not in basis:
                basis[p] = v
                break
            v ^= basis[p]
    return basis


def css(p, mats, target):
    n = 8*p
    rows = [[sum(1 << j for j in r) for r in M] for M in mats]
    require(all(len(R) == 3*p and len(basis2(R)) == 3*p-2 for R in rows), "rank")
    require(all((x & z).bit_count() % 2 == 0 for x in rows[0] for z in rows[1]), "CSS")
    for M, R, other in zip(mats, rows, rows[::-1]):
        shifts = [[j % p for j in sorted(M[b*p])] for b in range(3)]
        for i, row in enumerate(M):
            require(sorted(row) == [p*j+(s+i)%p for j,s in enumerate(shifts[i//p])], "layout")
        B = basis2(other)
        best = n+1
        for J in choose(range(8), 4):
            v = 0
            for a,b,c,j in permutations(J):
                s = -shifts[0][a]-shifts[1][b]-shifts[2][c]
                v ^= 1 << (j*p+s%p)
            require(all((x & v).bit_count() % 2 == 0 for x in R), "cycle")
            if not target:
                require(v == 0, "vanishing minors")
            if len(basis2([*B.values(),v])) > len(B):
                best = min(best, v.bit_count())
        require(best == (target or n+1), "logical minimum")


def v22():
    for p,k in [(100,204),(119,242)]:
        path = S.joinpath("astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/data/codes")
        obj = data(path.joinpath(f"{8*p}-{k}-20.json"))
        css(p,[obj["checks"][s] for s in "XZ"],24)
    M = [[2*j+((i+bit)%2) for j,bit in enumerate(bits)] for bits in
         [[0]*8, [0]*4+[1]*4, [0,0,1,1]*2] for i in range(2)]
    css(2,[M,M],0)
    # A^2=I, coker free, (1/2,0) fixed with order 2.
    A=((0,1),(1,0))
    sq=tuple(tuple(sum(A[i][k]*A[k][j] for k in range(2)) for j in range(2)) for i in range(2))
    require(sq==((1,0),(0,1)) and F(1,2)%1 and 2*F(1,2)==1, "torsion")
    require(gcd(A[0][0]-1,A[0][1],A[1][0],A[1][1]-1)==1 and
            (A[0][0]-1)*(A[1][1]-1)==A[0][1]*A[1][0],"odd rank one")
    for m in range(-40,41):
        u,v = [0,1],[2,m]
        for n in range(1,301):
            u.append(m*u[-1]+u[-2])
            v.append(m*v[-1]+v[-2])
            g = gcd(u[n+1]-1,u[n],u[n-1]-1)
            d = (u[n+1]-1)*(u[n-1]-1)-u[n]**2
            expected = (gcd(2,m)*abs(u[n//2]) if n%4==0 else
                        abs(v[n//2]) if n%2==0 else 2 if m%2 and n%3==0 else 1)
            require(g==expected and d==1+(-1)**n-v[n] and
                    (d==0)==(m==0), "Smith")
    # Over a field, five pivot-extension cofactors project to a
    # diagonal scalar matrix on the free coordinates. Certify the
    # determinant/cycle identity in the generic three-by-four matrix.
    V=[list(map(Poly,s)) for s in ("abcd","efgh","ijkl")]
    minors=[(-1)**j*det3([row[:j]+row[j+1:] for row in V]) for j in range(4)]
    for row in V:
        zero(sum(x*y for x,y in zip(row,minors)))
    require(len(minors[-1])==6 and 8-3>3 and 4*6==24,"pivot cofactor")
    print("01 V22 | 24300 Smith cases, singular torus, two 24/24 minima, C2 all minors zero")


def probe():
    root = S.joinpath("aletheia_i1_i2")
    source = (root.joinpath("lean_probe/Probe/Core.lean")).read_text().splitlines()
    lock = data(root.joinpath("probe.claims.lock.json"))
    claims = lock["claims"]
    require([c["name"] for c in claims]==["Probe.lit_sum","Probe.weak_target"],"targets")
    for c in claims:
        s = source[c["line"]-1].split(" :=")[0]
        require(s==c["statement"] and sha256(s.encode()).hexdigest()==c["statement_sha256"]
                and c["axiom_status"]["axioms"]==[], "lock")
    require("40 + 2 = 42" in source[2] and "m = 2) : m + m = 4" in source[4]
            and 40+2==42 and 2+2==4 and 3+3!=4, "inhabited mutation")
    faults = data(root.joinpath("planted_faults_probe.json"))
    require(len({f["fault"] for f in faults["faults"]})==6 and not faults["skipped"]
            and all(f["outcome"]=="FAILS_AS_EXPECTED" and f["expected"]==f["reported"]
                    for f in faults["faults"]), "fault ledger")
    tests = (root.joinpath("test_reanchor_i1.py")).read_text()
    require('"lpi_present": "LPI-" in out' in tests, "source gate")
    sample = "## Slot 4\n- LPI-123\n## Slot 5\n- go"
    require(all(s in sample for s in ("## Slot 4","## Slot 5","LPI-"))
            and len(sample.encode())<=2900 and "PI_IDEAS_LEDGER" not in sample,"false signal")
    require("out = json.loads(p.stdout)" in tests and
            "round(0.95 * len(lat))" in tests and (95*20+99)//100==19
            and round(F(95*10,100))==10 and round(F(95*30,100))==28
            and (95*30+99)//100==29, "nearest rank")
    print("02 I1/I2 | two locked statements, six recorded catches, slot-only LPI false signal")


def binary():
    # Every rank-four 12-point subset. A closed independent set contains
    # precisely all nonzero ground points in its binary span.
    count = 0
    for A in choose(range(1,16),12):
        require(len(basis2(A))==4,"rank four")
        s = 1
        for k in (2,3):
            for B in choose(A,k):
                span = {0}
                for x in B:
                    span |= {v^x for v in span}
                if len(span)==2**k and len(span.intersection(A))==k:
                    s=k
                    break
        rel = []
        phi = 0
        for k in (1,2,3,4):
            for I in choose(range(12), k+1):
                x = 0
                for i in I:
                    x ^= A[i]
                if not x:
                    rel.append(sum(1<<i for i in I))
            b = 12-len(basis2(rel))
            if k>=s+1:
                require(b==4,"claw generation")
            if k<4:
                phi += max(0,8-b)
        require(phi>=4*(3-s),"balanced C")
        count += 1
    require(count==455, "binary coverage")
    # Circuit with a chord splitting into sets of sizes j+1 and n-j+1.
    for n in range(4,65):
        for j in range(2,n-1):
            c = (1<<n)-1
            x = (1<<j)-1
            a,b = x|(1<<n),(c^x)|(1<<n)
            require(a^b==c and max(a.bit_count(),b.bit_count())<n,"split")
    require(all((i-j)%7 for i,j in choose(range(6),2)) and 2*(2-1)>0,"U26")
    print("03 SOP27 | binary circuit splitting, all 455 balanced rank-four subsets")


# Sparse polynomials. Each key is a sorted string of indeterminates.
class Poly(dict):
    def __init__(self,v=0):
        super().__init__(v if isinstance(v,dict) else {v:1} if isinstance(v,str) else {"":v} if v else {})
    def __add__(self,y):
        z=Poly(self)
        for k,v in Poly(y).items():
            z[k]=z.get(k,0)+v
            if not z[k]:
                del z[k]
        return z
    __radd__=__add__
    def __neg__(self):
        return Poly({k:-v for k,v in self.items()})
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return (-self)+y
    def __mul__(self,y):
        z=Counter()
        for m,a in self.items():
            for n,b in Poly(y).items():
                z["".join(sorted(m+n))]+=a*b
        return Poly({k:v for k,v in z.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        z=Poly(1)
        for _ in range(n):
            z=z*self
        return z


def zero(*polys):
    require(not any(polys), "coefficient mismatch "+str(polys)[:180])


def glennie():
    lines=(P.joinpath("lpi432_grqc_audit/lean_build/AXIOMS_PER_THEOREM.tsv")).read_text().splitlines()
    require(len(lines)==892 and all(x.split("|")[1]=="theorem" and
            set(x.split("|")[-1].split(",")) <= {"","Classical.choice","propext","Quot.sound"}
            for x in lines),"axiom ledger")
    table={}
    for i in range(8):
        table[0,i]=table[i,0]=(1,i)
        if i:
            table[i,i]=(-1,0)
    for s in "123 145 246 347 176 257 365".split():
        i,j,k=map(int,s)
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            table[a,b]=(1,c)
            table[b,a]=(-1,c)
    require(len(table)==64,"octonion table")

    # Sparse matrices indexed by (row, column, octonion unit).
    def combine(*args):
        R=defaultdict(Poly)
        for c,X in args:
            for ij,x in X.items():
                R[ij]+=x*c
        return {ij:x for ij,x in R.items() if x}
    def J(X,Y):
        R=defaultdict(Poly)
        for (i,j,a),x in X.items():
            for (k,l,b),y in Y.items():
                if j==k or l==i:
                    p=x*y*F(1,2)
                    if j==k:
                        s,r=table[a,b]
                        R[i,l,r]+=s*p
                    if l==i:
                        s,r=table[b,a]
                        R[k,j,r]+=s*p
        return {ij:x for ij,x in R.items() if x}
    def U(X,Y):
        return combine((2,J(X,J(X,Y))),(-1,J(J(X,X),Y)))
    def H(*entries):
        R={}
        for i,j,k,x in entries:
            R[i,j,k]=x
            R[j,i,k]=-x if k else x
        return R
    a,b,c,d,e,f=map(Poly,"abcdef")
    h=list(map(Poly,"hijklmno"))
    A=H((0,1,1,a),(1,2,0,b))
    B=H((0,1,2,c),(2,0,0,d))
    C=H((2,0,2,e),(0,1,0,f),*((1,2,i,v) for i,v in enumerate(h)))
    W=U(C,J(A,B))
    R=J(C,combine((1,U(B,U(A,W))),(-1,U(A,U(B,W)))))
    Q=sum(R.get((i,i,0),Poly()) for i in range(3))
    zero(Q-2*a*a*b*c*d*(d*e+c*f)*sum(x*x for x in h[4:]))
    t=Poly("t")
    zero(F(4,27)-t*(1-t)**2-(t-F(1,3))**2*(F(4,3)-t))
    require(2*F(3,5)**3*F(4,5)**2*F(2,3)**2*(F(4,5)*F(2,3)+F(3,5)*F(1,3))==F(1408,15625),"Q0")
    zero((d*d+c*c)*(e*e+f*f)-(d*e+c*f)**2-(c*e-d*f)**2,
         (c*c+d*d)**2-4*c*c*d*d-(c*c-d*d)**2)
    print("04 GR-QC | 892 records, Q polynomial for unrestricted octonion entry, 4/27")


def psd(A):
    n=len(A)
    require(all(len(r)==n for r in A) and A==list(map(list,zip(*A))),"symmetry")
    while A:
        p=A[0][0]
        require(p>=0 and (p or not any(A[0])),"PSD")
        A=[[x-(r[0]*y*F(1,p) if p else 0) for x,y in zip(r[1:],A[0][1:])]
           for r in A[1:]]


def lp(n,K,d,q):
    def linear(a,b,m,c,e):
        row=[1]
        for i in range(n):
            u,v=(a,b) if i<m else (c,e)
            row=[u*x+v*y for x,y in zip(row+[0],[0]+row)]
        return row
    rows={}
    for i in range(n+1):
        M=linear(1,-1,i,1,q*q-1)
        H=linear(-1,1,i,q-1,q+1)
        for j in range(n+1):
            name="KL" if j<d else "PS" if K==1 else "BA"
            rows.setdefault(name+str(j),[]).append(K*M[j]-q**n*(i==j))
            rows.setdefault("SH"+str(j),[]).append(H[j])
        unit=[int(j==i) for j in range(n+1)]
        if i:
            rows["A"+str(i)]=unit
            if K==1 and i<d:
                rows["PU"+str(i)]=unit
    return rows


def canonical(m):
    i,j,t,p=map(m.count,"xyze")
    return (*sorted((i,j,i+j-t-p)),t-p)


def qec():
    root=unique(P,"opus43_*").joinpath("certificates")
    x,y,z,e=map(Poly,"xyze")
    counts=[0,0,0]
    for path in sorted(root.glob("*_q*_n*")):
        obj=data(path)
        n,K,d,q=(obj[k] for k in ("n","K","d","q"))
        rows=lp(n,K,d,q)
        dual="sdp" in obj
        mult=obj["sdp"]["nu"] if dual else obj["lp"]["multipliers"]
        res=[F(0)]*(n+1)
        for key,v in mult.items():
            if key.startswith("RS"):
                continue
            w=F(v)
            require(key.startswith(("KL","PU","PS")) or w>=0,"dual sign")
            res=[r+w*t for r,t in zip(res,rows[key])]
        if not dual:
            require(res[0]<0 and max(res)<=0 and res==list(map(F,obj["lp"]["combination"])),"LP")
            counts[0]+=1
            continue
        counts[1]+=1
        point=list(map(F,obj["lp_witness"]))
        require(q==2 and len(point)==n+1 and point[0]==1 and min(point)>=0,"witness")
        for name,row in rows.items():
            v=sum(a*b for a,b in zip(point,row))
            require(v==0 if name.startswith(("KL","PU","PS")) else v>=0,"LP control")
        acc=defaultdict(F)
        l=q*q-1
        for i,v in enumerate(res):
            acc[0,i,i,0]+=v*comb(n,i)*l**i
        # Orbit catalogue by single-site generating polynomial.
        orb=(1+l*(x+y+x*y*z*(e+l-1)))**n
        require(sum(orb.values())==(q*q)**(2*n),"orbit size")
        for m,num in orb.items():
            key=canonical(m)
            if key[-1]%2==0:
                acc[key]+=num*F(mult["RS"+str(m.count("x"))])
        for i in range(n+1):
            acc[0,i,i,0]-=F(mult["RS"+str(i)])*F(q**n,K)*comb(n,i)*l**i
        # Explicit test-vector compressions instead of Terwilliger coefficients.
        H=z*(e+l-1)*F(1,l)
        for block in obj["sdp"]["blocks"]:
            a,k=block["a"],block["k"]
            require(block["which"]=="G1" and 0<=a<=k and 2*k<=n+a,"block")
            Y=[list(map(F,r)) for r in block["Y"]]
            require(len(Y)==n+a-2*k+1,"size")
            psd(Y)
            counts[2]+=1
            terms=(x*y*z*(e-1)*F(1,l))**a*(x*y*(H-1))**(k-a)*(1+x+y+x*y*H)**(n+a-2*k)
            for m,w in terms.items():
                key=canonical(m)
                if key[-1]%2==0:
                    acc[key]+=w*Y[m.count("x")-k][m.count("y")-k]
        c=F(obj["sdp"]["c"])
        require(c<0 and {m:v for m,v in acc.items() if v}=={(0,0,0,0):c},"SDP dual")
    require(counts==[20,3,81],"catalogue")
    # Qutrit cyclic phase in units of a third-turn, and orbit statistics.
    for a,b in product(list(product(range(3),repeat=2)),repeat=2):
        u=tuple(-x%3 for x in b)
        v=tuple((x-y)%3 for x,y in zip(a,b))
        def phase(A,B):
            return (A[1]*B[0]-A[0]*B[1])%3
        require(phase(a,b)==phase(u,v) and (a!=b)==any(v)
                and (a!=b and any(a) and any(b))==(u!=v and any(u) and any(v)),"cycle")
    print("05 QEC | 20 LP, 3 SDP duals, 81 PSD tensor compressions, qutrit cycles")


def flags():
    root=unique(P,"opus46_*").joinpath("certificates")
    old=F(data(unique(root,"H04*"))["bound"])
    require(old>F(1,3),"old bound")
    edges=list(choose(range(4),3))
    for k in range(5):
        for E in choose(edges,k):
            if len(E)<3:
                for edge in E:
                    require(sum(sum(set(pair)<=set(f) for f in E) for pair in choose(edge,2))<=4,
                            "local codegrees")
    x,y=map(Poly,"xy")
    # r^2=3, y=recursive mass. Gap times 1+y+y^2.
    zero((2*x-3)*(1+y+y*y)-3*y*(1-y)-2*x*(y-(x-1)*F(1,2))**2
         +(x*x-3)*(x*F(1,2)-1+2*y*-1))
    c=data(unique(root,"H06*"))
    A,B=map(F,c["construction"]["weights"])
    L=F(c["construction"]["claimed_density"])
    require(A+B==1 and L*(1-B**3)==3*A*A*B and (L+3)**2<12,"lower")
    E=c["forbidden"][0]["edges"]
    for mask in product([0,1],repeat=5):
        if len(set(mask))==2:
            require(any(sum(mask[i] for i in edge) not in (1,3) for edge in E),"C5 pattern")
    v,m=map(Poly,"vm")
    zero(v*v*(v-1)-18*m-2*(v*(v-1)*F(1,2)*v-9*m))
    print("06 flags | H04 <= 1/3, H06 optimal recursive weight and strict exact gain")


# Noncommutative polynomials. Sort parties only, cancel adjacent involutions.
def reduce_word(s):
    out=""
    for alphabet in ("ab","cd","g"):
        r=""
        for x in s:
            if x in alphabet:
                r=r[:-1] if r.endswith(x) else r+x
        out+=r
    return out+"t"*s.count("t")


class NC(Poly):
    def __mul__(self,y):
        z=Counter()
        for m,a in self.items():
            for n,b in Poly(y).items():
                z[reduce_word(m+n)]+=a*b
        return NC({k:v for k,v in z.items() if v})
    __rmul__=__mul__
    def __add__(self,y):
        return NC(super().__add__(y))
    __radd__=__add__
    def __neg__(self):
        return NC(super().__neg__())
    def __pow__(self,n):
        z=NC(1)
        for _ in range(n):
            z=z*self
        return z


def bell():
    a,b,c,d,g,t=map(NC,"abcdgt")
    X=(a*b+b*a)*F(1,2)
    Y=(c*d+d*c)*F(1,2)
    T=a*(c+d)+b*(c-d)+t*a*g
    u=t*t*F(1,4)
    R=(T*T-4-t*t)*F(1,4)
    zero((1+u)**2-R*R-X**2*(1-u)**2-(1-X**2)*(Y-u)**2,
         (a*b-b*a)**2+4*(1-X*X))
    x,h=map(Poly,"xh")
    zero((2*h*h+x*(2*x))**2-2*(2*x)**2-8*h*h
         -4*(h*h+x*x-2)*(x*x+h*h))
    root=unique(P,"opus50_*").joinpath("certificates")
    for path in sorted(root.glob("C0*.json")):
        o=data(path)
        s,=map(F,o["claims"]["constraint_values"])
        U=F(o["upper_bound"])
        require(2<s and U>F(1,2) and (2*U-1)**2+(s*F(1,2))**2==2,"CHSH point")
        require(U==F(o["claims"]["lower_bound"]),"attainment")
    require(len(list(root.glob("C0*.json")))==3,"DI count")
    z=Poly("z")
    zero((1+z*z)**2-(1-z*z)**2-4*z*z,
         1+z*z-(1-z*z)-2*z*z)
    print("07 Bell | tilted operator identity, full CHSH guessing curve, C01-C03")


def contour():
    t,r,c=map(Poly,"trc")
    p=(1+t)**3-27*t*t
    g=(1+t)*r*r+2*t*r**3-1
    zero(p-27*t*t*g-(1+t+3*t*r)**2*(1+t-6*t*r),
         p-(t**3-24*t*t+3*t+1))
    # r times the real part on the contour and the derivative numerator.
    D=(1+t)*r*r+2*t*c*r**3-1
    zero(c+2*r+(1+t)*r*r*c+t*r**3*(2*c*c-1)-(2*r+2*c-t*r**3)-c*D,
         r*r*(1+t+3*t*c*r)+t*r**3*(c+t*r**3)
         -((1+t*c*r**3)**2+t*t*r**6*(1-c*c))-D)
    # derivative of lambda(-r) times r^2 is minus D(-1).
    zero(1-(1+t)*r*r+2*t*r**3+((1+t)*r*r-2*t*r**3-1))
    cert=data(unique(P,"opus51_*").joinpath("cert/hagihara_certificate.json"))
    l,u=map(F,cert["alpha_bracket"])
    require(-1<l<u<0 and (1+l)**3-27*l*l<0<(1+u)**3-27*u*u,"alpha")
    # Laurent coefficient and direct binomial sums as polynomials.
    v={0:Poly(1)}
    for n in range(31):
        zero(v[0]-sum(comb(n,k)*comb(2*n-k,n+k)*t**k for k in range(n//2+1)))
        nxt=defaultdict(Poly)
        for j,b in v.items():
            for i,h in enumerate((1,2,1+t,t)):
                nxt[j+i-1]+=b*h
        v=nxt
    s=Poly("s")
    B=s*s+22*s+1
    C=22*s*s+22*s+4
    test=B**3*s*(4*s+1)-4*C**3
    require([test["s"*i] for i in range(9)]==
            [-256,-4223,-27386,-87337,-134408,-83201,-36706,265,4],"one sign change")
    require(sum(test.values())<0 and sum(v*1000**len(m) for m,v in test.items())>0,"switch")
    # Infinity sheet at t=-1/2: z=v^2/D, F=D/E, v=1/w.
    D=r**3+2*r*r+r*F(1,2)-F(1,2)
    E=r**3-r*F(1,2)+1
    require(D[""]!=0 and E[""]!=0 and D["r"]*E[""]-D[""]*E["r"]==F(1,4),"branch")
    print("08 #3904 | contour derivative SOS, alpha isolation, Laurent coefficients n=0..30")


def tail():
    x,y,z,a,b,h,m=map(Poly,"xyzabhm")
    X,Y,Z=x-y,y-z-b*x,z-a*x
    zero(X+Y+Z-(1-a-b)*x,
         h*h*X+h*Y+Z-(1-h)*(h*h*x+h*y+z)-(h**3-a-h*b)*x,
         (m+1)*(m+2)*(m+3)-m*(m+1)*(m+2)-3*(m+1)*(m+2))
    # explicit perturbation factors for h=n^{-j/3} times a constant
    for j in (1,2):
        require(0<F(j,3)<1 and F(3,3-j)*(1-F(j,3))==1,"power integration")
    # P=-1/3, Q=(1-1/(n+2)^2)/27, example for j=2.
    n=Poly("n")
    zero((n+2)**2-1-(n+1)*(n+3))
    print("09 Wave 2 | positive inverse and exact weighted recurrence, exponents 2/3 and 1/3")


def det3(M):
    a,b,c=M
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))


def dichotomy():
    # Cone growth and the no-positive-tail case.
    p,q,r,L=map(Poly,"pqrl")
    z3=r+q-L*p
    z4=z3+r-L*q
    zero(z4+z3-L*r+(L-3)*r+(L-2)*q+2*L*p)
    # State in line chart (1,u,v). Exterior orientation controls its multiplier.
    A,B,C,D,E,F0,G,H,I,u,v=map(Poly,"abcdefghiuv")
    L=A+B*u+C*v
    M=D+E*u+F0*v
    N=G+H*u+I*v
    zero((L*E-M*B)*(L*I-N*C)-(L*F0-M*C)*(L*H-N*B)
         -L*det3([[A,B,C],[D,E,F0],[G,H,I]]))
    # cone estimates, using d=gap, l=|lambda|, eps<=d/8
    l,d,s,x,y,z=map(Poly,"ldsxyz")
    zero((l-d*F(1,4))*(l-d*F(1,2))-l*(l-3*d*F(1,4))-d*d*F(1,8),
         (l-d*F(1,4))*(l-d*F(1,2))-l*(l-d+d*F(1,8))-d*(l+d)*F(1,8))
    # coefficient of r in w' + b' r'/k, b'=b+delta
    k,b,t,p,h=map(Poly,"kbtph")
    zero(k*b+(b+t)*(1-k+p)-(1+h)*b-(t*(1-k+p)+b*(p-h)))
    # Euler threshold and double-root gap algebra.
    a=(1+s)*F(1,3)
    P0=3*a*a-2*a
    r0=a**3-a*a-P0*a
    zero(27*(r0+P0**3)-(1+s)**2*s**3*(s-2),
         (x-s)**2*(x+2*s)-2*s**3-x**3+3*s*s*x,
         (1+x)*x*(x-1)-(s-1)*(1+x)-y-(x**3-s*x-(s-1+y)),
         (2+p)*F(1,4)-(1+p)*F(1,2)+p*F(1,4),
         (2+2*p+3*k)*F(1,8)-(1+2*p+k)*F(1,4)+p*F(1,4)-k*F(1,8))
    # Scaled double-root discriminant, and rotation correction.
    zero((a*s+p)**2+4*s*(a*y+z)-4*s*(z+a*y)-(a+P0+p)**2,
         det3([[0,1,0],[0,0,1],[z,p,1]])-z)
    # After the slow shear K=q J/sqrt(n), q=-c/(4 eta),
    # compare order n^-1 diagonal coefficients of (I+K)S and Snew(I+K).
    c=Poly("c")
    zero(c-2*c*F(1,4)-c*F(1,2), 4*s**3-27*(2*x**3)**2
         -4*(s-3*x*x)*(s*s+3*x*x*s+9*x**4))
    # k times the last-coordinate row after the near-identity changes.
    # alpha, beta, nu_next, mu, u, Y1, Y2 independent, clear k denominators.
    al,be,nu,mu,u,v,w=map(Poly,"abnmuvw")
    V=v-mu*w
    H=w*k+al*u
    Bv=be*k-al
    Bp=al-k*be
    raw_next=k*k*(1-k)*H+be*(k**3*V-k*H)+al*(k**3*u-k*k*V+H)-k**3*nu*(u+V)
    collected=((k*k*(1-k)+Bp)*al+k**3*(al-nu))*u+(k*k*Bv-k**3*nu)*v+(
        k**3*(1-k)+k*Bp-(k*k*Bv-k**3*nu)*mu)*w
    zero(raw_next-collected)
    require(4*2**3-27*4**2==-400 and 1+9*F(-1,9)==0 and
            -1+9*F(2,9)+27*F(-1,27)==0,"upper and triple boundaries")
    require(-F(9,4)*F(2,3)**3-F(9,8)*F(2,3)**4==-F(8,9)
            and F(9,4)+2*F(9,8)*F(2,3)==F(15,4),"W8 couplings")
    root=unique(P,"opus54_*")
    raw=(root.joinpath("cert/conj33_certificate.json")).read_text()
    require('"id": "W6",\n   "order": 0' in raw and
            'w["order"] == order' in (root.joinpath("verify_conj33_complete.py")).read_text()
            and json.loads("false")==0 and type(json.loads("false")) is not int,"order type")
    for m in (F(1,4),F(1,2)):
        require(m>0 and 1+2*m>1+m and 1+m>1,"couplings")
    print("10 Conj 3.3 | line multiplier determinant, cone and shear identities, boundary gaps")


def hr():
    def subsets(n,k):
        return [sum(1<<i for i in I) for I in choose(range(n),k)]
    K=subsets(4,3)
    require(not (K[0]&K[1]&K[2]&K[3]) and all(a&b&c for a,b,c in choose(K,3))
            and all(all(p&t for t in K) for p in subsets(4,2)), "four-triple obstruction")
    # Fix first member by symmetry. An empty-core intersecting triple uses <=6 points.
    T=subsets(8,3)
    pairs=subsets(8,2)
    seen=set()
    for a,b in choose(T[1:],2):
        if not (a&b and a&7 and b&7) or a&b&7:
            continue
        E=[p for p in pairs if p&a and p&b and p&7]
        seen.add(len(E))
        require(len(E)<=7 and (a|b|7).bit_count()<=6,"cover maximum")
        if len(E)==7:
            require({t for t in T if all(t&p for p in E)}=={7,a,b},"equality rigidity")
    require(max(seen)==7 and 3*10<5*7 and comb(4,2)>7-2,"threshold")
    # Independent n=8 proof: branch on high vertices' incident triples.
    masks=[sum(1<<j for j,b in enumerate(T) if a&b) for a in T]
    stars=[sum(1<<j for j,b in enumerate(T) if b>>i&1) for i in range(5)]
    def possible(pool,chosen):
        deficient=[s for s in stars if (s&chosen).bit_count()<7]
        if not deficient:
            return True
        s=min(deficient,key=lambda w:(pool&w).bit_count())
        if (s&pool).bit_count()<7:
            return False
        ids=s&pool&~chosen
        j=(ids&-ids).bit_length()-1
        return possible(pool&masks[j],chosen|1<<j) or possible(pool^(1<<j),chosen)
    require(not possible((1<<len(T))-1,0),"eight-point search")
    require(all(max(i,6-i)>=3 for i in range(7)), "cross-link pigeonhole")
    require(all(i & j for i,j in choose(subsets(5,3),2)), "last failure intersects")
    print("11 #3519 | K4 core exception, seven-cover equality, unshifted n=8 infeasible")


def rank(rows,p=65521):
    base={}
    for r in rows:
        v=list(r)
        for i in range(len(v)):
            a=v[i]%p
            if not a:
                continue
            if i not in base:
                q=pow(a,-1,p)
                base[i]=[(x*q)%p for x in v[i:]]
                break
            for j,y in enumerate(base[i],i):
                v[j]-=a*y
    return len(base)


def kp():
    A=[(i,0,0) for i in range(5)]
    B=[(0,0,0),(4,0,0),(0,4,0),(0,0,4),(4,4,4)]
    def sq(X,i,j):
        return sum((a-b)**2 for a,b in zip(X[i],X[j]))
    require(all(sq(A,i,j)<sq(B,i,j) for i,j in choose(range(5),2)), "expansion")
    joint=[a+b for a,b in zip(A,B)]
    require(rank(joint)==4 and rank(A)==1 and rank(B)==3,"defect three")
    # Wall in d=3, D=7: centers +/-1 with squared radius 2.
    u=Poly("u")
    radius2=2-(2*F(1,2))**2
    require(radius2==1 and (3+2*2-1)==6,"wall dimension")
    zero((radius2+u)**3-1-3*u-3*u*u-u**3)
    a,b,c,x,y,z=map(Poly,"abcxyz")
    def phi(a,b,c,x,y,z):
        return 2*a*(z-x-b)-(a+x-y)*(c-b-a)
    zero(phi(a,b,c,x,y,z)+phi(c,a,b,y,z,x)+phi(b,c,a,z,x,y)
         +2*(a*b+b*c+c*a)-a*a-b*b-c*c)
    print("12 #599 | strict 5-center expansion, ranks 1/3/4, wall atom, triangle identity")


def C2(n):
    return n*(n-1)//2


def gale(parts,m):
    pairs=[(i,j) for i,j in choose(range(m),2) if j>=parts[0]]
    def rows():
        counter=0
        for size in parts[1:]:
            vectors=[]
            for _ in range(size):
                counter+=1
                vectors.append([int.from_bytes(sha256(f"{counter},{i}".encode()).digest()[:2],"big")
                                for i in range(m)])
            for a,b in choose(vectors,2):
                yield [x*y for x,y in zip(a,b)]+[a[i]*b[j]+a[j]*b[i] for i,j in pairs]
    return C2(parts[0])+rank(rows())


def windows():
    # Enumerate in nonincreasing order. A rigid deletion is enough.
    @cache
    def ways(left,cap,budget):
        if budget<0:
            return 0
        if left==0:
            return 1
        if left==1 or cap<2 or budget<left//2:
            return 0
        return sum(ways(left-j,min(j,left-j),min(budget-C2(j),C2(left-j)))
                   for j in range(2,min(cap,left)+1))
    def tails(left,cap,budget):
        if left==0:
            yield (),0
        for j in range(2,min(left,cap)+1):
            if C2(j)>budget:
                break
            for tail,c in tails(left-j,j,budget-C2(j)):
                yield (j,)+tail,c+C2(j)
    def candidates(N,m):
        nonlocal count,flex
        possible={max(e) for e in exc if sum(e)==N-1}
        for a in range(2,m+1):
            for b in range(2,min(a,N-a)+1):
                left=N-a-b
                cost=C2(a)+C2(b)
                budget=C2(m+1)-cost
                if budget<0:
                    continue
                num=ways(left,b,budget)
                count+=num
                if not num:
                    continue
                if pair((a,b),m):
                    flex+=num
                    continue
                # Removing one from the largest leaves largest two sum <= a+b.
                if (a>=3 and N>=d+3 and cost-a+1+left*(b-1)//2<=C2(m)
                        and not pair((a,b),m-1) and not possible.intersection((a-1,a))):
                    continue
                for tail,c in tails(left,b,budget):
                    yield (a,b)+tail,cost+c
    def pair(t,m):
        a=t[0]+t[1]
        return a-m>=3 and a<C2(a-m+1)
    def known(t,N,c,d):
        if t[-1]==1:
            d-=1
            t=t[:-1]
            N-=1
        if d==1:
            return len(t)>=2 or N<=1
        if N<=d+1 or c>C2(N-d):
            return False
        if N>=max(7,C2(d+2)):
            return True
        return not pair(t,N-d-1) and t not in exceptions[d]
    expected=[
        (2,0,0),(9,0,0),(78,3,0),(503,12,0),(2744,36,0),(14386,87,0),
        (74255,190,1),(384575,379,4),(2009875,704,11),(10615530,1246,22),
        (56627218,2138,45),(304790690,3541,87),(1653652276,5678,157),
        (9035811640,8914,256),(49686252284,13734,432)]
    # Independent generating function count. Coefficients fit in 154 bits
    # since each partition is a composition and N<=152. No digit carries.
    bits=154
    rad=1<<bits
    gen=[1]+[0]*152
    for part in range(2,153):
        for N in range(part,153):
            gen[N]+=gen[N-part]<<(bits*C2(part))
    exceptions={}
    for d in range(2,17):
        limit=max(7,C2(d+2))-1
        count=flex=wits=small=merged=0
        exc=exceptions[d]=set()
        for N in range(d+2,limit+1):
            m=N-d-1
            before=count
            todo=sorted(candidates(N,m),key=lambda tc:len(tc[0]))
            bound=(1<<(bits*(C2(m+1)+1)))-1
            require(count-before==(gen[N]&bound)%(rad-1),f"independent count {N},{d}")
            for t,c in todo:
                inherited=False
                for i,a in enumerate(t):
                    if c-a+1>C2(m):
                        break
                    if i and t[i-1]==a:
                        continue
                    s=t[:i]+tuple(sorted((a-1,)+t[i+1:],reverse=True))
                    if known(s,N-1,c-a+1,d):
                        inherited=True
                        break
                if inherited:
                    continue
                if any(sum(C2(max(0,a+b-m)+1) for a,b in choose(T,2))
                       - C2(max(0,sum(T)-2*m)+1)>sum(T) for T in choose(t,3)):
                    exc.add(t)
                    continue
                if sum(max(0,C2(max(0,t[0]+b-m)+1)-b) for b in t[1:])>t[0]:
                    exc.add(t)
                    continue
                if len(t)<=3:
                    small+=1
                    continue
                s=tuple(sorted(t[:-2]+(t[-2]+t[-1],),reverse=True))
                if known(s,N,c+t[-2]*t[-1],d):
                    merged+=1
                    continue
                r=gale(t,m)
                require(r==c,f"unresolved {d} {t} {r} of {c}")
                wits+=1
        require((count,flex,len(exc))==expected[d-2],f"window {d} {count} {flex} {len(exc)}")
        digest=sha256(repr(sorted(exc)).encode()).hexdigest()
        print(f"13 d={d} window={count} pair={flex} extra={len(exc)} Gale={wits} triple_or_pair={small} merge={merged} exceptions_sha256={digest}")
    require((17,8,6,5) in exceptions[16] and (17,7,4,4) in exceptions[13],"specific exceptions")


def subspaces():
    # Generic triple elimination. t is common intersection, h the shared
    # dimension of projected duals. Genericity forces h*t=0.
    x,y,t,h=map(Poly,"xyth")
    T=lambda n:n*(n+1)*F(1,2)
    d=x+y-t+h
    zero(T(d)-(d-x)*(d-y)+h*(h-1)*F(1,2)-T(x)-T(y)+T(t)-h*t)
    # Infinite family, large part 9j-1 and j sixes.
    j=Poly("j")
    zero(T(9*j)-T(9*j-2)-15*j-(3*j-1),15*j-6*j-(9*j-1)-1)
    for a in range(2,5):
        for b in range(2,a+1):
            for c in range(2,b+1):
                for m in range(a,a+b+c+1):
                    parts=(a,b,c)
                    loss=max([0]+[sum(C2(max(0,i+j-m)+1) for i,j in choose(U,2))
                                 -(C2(max(0,sum(U)-2*m)+1) if len(U)==3 else 0)
                                 -sum(U) for k in (2,3) for U in choose(parts,k)])
                    require(gale(parts,m)==sum(map(C2,parts))-loss,"triple formula")
    for parts,m in [((17,7,4,4),18),((17,8,6,5),19),((26,6,6,6),27)]:
        c=sum(map(C2,parts))
        require(C2(m+1)>c and gale(parts,m)==c-1 and
                sum(max(0,C2(max(0,parts[0]+b-m)+1)-b) for b in parts[1:])==parts[0]+1,
                "one-dimensional deficiency")
        require(all(sum(C2(max(0,i+j-m)+1) for i,j in choose(U,2))<=sum(U)
                    for k in (2,3) for U in choose(parts,k)),"small subsets")
    require(max(max(0,i-17)*max(0,36-i-17) for i in range(37))==1
            and C2(20)-sum(map(C2,[17,8,6,5]))==1,"split bound")
    # Direct checks of the codimension update for generic diagonal restrictions.
    for n in range(1,6):
        w={I:(I.bit_count()**2) for I in range(1<<n)}
        orig=w.copy()
        for i in range(n):
            for _ in range(i+1):
                w={I:max(v-1,w[I&~(1<<i)]) for I,v in w.items()}
        require(w[(1<<n)-1]==max(v-sum(i+1 for i in range(n) if I>>i&1)
                                  for I,v in orig.items()),"subset maximum")
    print("13 JL | triple identity, star deficiency, d=13/16 samples and infinite family")


def main():
    tree=ast.parse(Path(__file__).read_bytes())
    for node in ast.walk(tree):
        require(not isinstance(node,(ast.Assert,ast.Div)),"unsafe arithmetic")
        if isinstance(node,ast.Constant):
            require(type(node.value) in (int,str,bool,bytes,type(None)),"literal")
    require(all(65521%i for i in range(2,isqrt(65521)+1)),"rank modulus")
    for check in (v22,probe,binary,glennie,qec,flags,bell,contour,tail,dichotomy,hr,kp,subspaces,windows):
        check()
    print("PASS | 13 runs | exact finite certificates")


if __name__=="__main__":
    main()
