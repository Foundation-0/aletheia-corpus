from math import isqrt
#!/usr/bin/env python3
"""Exact CPU referee checks for Zenodo 25580159. Python standard library only.

Run from anywhere next to raw/ and derived/lean/. Checks are active under -O.
See ASTRA_25580159_TOMOGRAPHY_AND_CONVERGENCE.md for the analytic arguments.
"""
import hashlib
import json
import os
import re
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "derived/lean"
C = Q(67923378519,10**10)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def source_check():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'set CUDA_VISIBLE_DEVICES=""')
    raw = ROOT / "raw"
    getsha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    check(getsha(raw/"ONE_Millennium.tex-9") ==
          "5e8fa442004d06b819351f114e882c91886850db7fc8380c18fe66852b80ba83", "TeX hash")
    gh = raw/"github_companion"
    for f in json.loads((gh/"GITHUB_COMPANION_MANIFEST.json").read_text()):
        check(getsha(gh/f["path"].replace("/","__"))==f["sha256"], "companion snapshot")
    modules = json.loads((LEAN/"manifest.json").read_text())
    check(modules["commit"]=="0862f3606e2997e25e9c9dc4e7d19fc7342f0490", "ref")
    names = set(re.findall(r"^import OneMillennium\.(\w+)",
                           (gh/"millennium__lean__OneMillennium.lean").read_text(),re.M))
    check(len(names)==16 and names=={m["name"] for m in modules["files"]}, "imports")
    for m in modules["files"]:
        p = LEAN/(m["name"]+".lean")
        check(getsha(p)==m["sha256"], "module digest")
        blob = p.read_bytes()
        check(hashlib.sha1(b"blob %d\0"%len(blob)+blob).hexdigest()==m["sha"], "git blob")
    axs = (gh/"millennium__lean__axiom_audit.txt").read_text().splitlines()
    check(len(axs)==len(set(axs))==756, "author axiom file")
    for line in axs:
        tag = line.split(": ",1)[1]
        check(tag.startswith("[") and tag.endswith("]") and
              set(tag[1:-1].split(", ")) <= {"","propext","Classical.choice","Quot.sound"}, "axiom list")
    print("Pinned TeX + companion, 16 imports, 756 supplied audit rows (51 empty). No Lean execution.")
    check(sum(x.endswith("[]") for x in axs)==51,"empty rows")


def tr(A):
    return [list(col) for col in zip(*A)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def mv(A,x):
    return [dot(row,x) for row in A]


def mm(A,B):
    return [[dot(row,col) for col in tr(B)] for row in A]


def eye(n,s=1):
    return [[s*int(i==j) for j in range(n)] for i in range(n)]


def solve(A,B):
    n = len(A)
    T = [list(map(Q,r+b)) for r,b in zip(A,B,strict=True)]
    det = 1
    for j in range(n):
        i = next(k for k in range(j,n) if T[k][j])
        if i!=j:
            T[i],T[j] = T[j],T[i]
            det = -det
        d = T[j][j]
        det *= d
        T[j] = [x/d for x in T[j]]
        for k in range(n):
            if k!=j:
                T[k] = [x-T[k][j]*y for x,y in zip(T[k],T[j])]
    return det, [r[n:] for r in T]


def inv(A):
    return solve(A,eye(len(A)))[1]


def det(A):
    return solve(A,[[] for _ in A])[0]


def positive(A):
    check(A==tr(A),"symmetry")
    return all(det([row[:k] for row in A[:k]])>0 for k in range(1,len(A)+1))


def primes_up_to(n):
    s = bytearray([1])*(n+1)
    for i in range(2,isqrt(n)+1):
        if s[i]:
            s[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if s[i]]


P = primes_up_to(82000)


def gram(n):
    M = [[-P[i+1]*(i==j)+P[i]*(i+1==j) for j in range(n+1)] for i in range(n)]
    return mm(M,tr(M))


def prime_spine():
    def minors(J,A,D,corrected=True):
        before,prev = 0,1
        for i in range(J):
            p,q = P[i:i+2]
            diag = q*q+(-3*p if corrected and i+1==J else p*p)
            cur = (D*diag-A)*prev - (D*P[i-1]*q)**2*before
            yield cur
            before,prev = prev,cur

    check(list(minors(6,33,5)) == [32,1884,282108,88004736,66299302212,3750310462404],"six minors")
    for J,A,D in [(9,27,4),(174,6792337,10**6),(200,6792337,10**6),(7980,67923378519,10**10)]:
        for m in minors(J,A,D):
            check(m>0,"tail-corrected head")
        print(f"Gram all N via tail: c={A}/{D} J={J} p[J+1]={P[J]} terminal bits={m.bit_length()}")
    check(m.bit_length()==499606,"YM.2 bit count")
    # A failed corrected terminal minor alone would not give an upper bound.
    for i,m in enumerate(minors(4059,67923378521,10**10,False),1):
        check(m>0 if i<4059 else m<0, "actual uncorrected Sturm bracket")
    print("Uncorrected G4059: one negative pivot at 6.7923378521, so infimum < 6.7923378521")
    src = (LEAN/"GramFloorVerified.lean").read_text()
    for J,A,D,S in [(9,27,4,10**6),(200,6792337,10**6,10**10)]:
        def getlist(label):
            block = src.split("def "+label+str(J)+" :",1)[1].split("[",1)[1].split("]",1)[0]
            return list(map(int,re.findall(r"\d+",block)))
        ps = getlist("primes")
        rs = getlist("pivots")
        check(ps==P[:J+1] and len(rs)==J,"Lean prime list")
        for i,r in enumerate(rs):
            p,q = ps[i:i+2]
            diag = q*q+(-3*p if i==J-1 else p*p)
            check(0<Q(r,S)<=diag-Q(A,D)-(Q((ps[i-1]*q)**2*S,rs[i-1]) if i else 0),
                  "rational lower pivots")
    print("Both Lean prime/pivot lists independently valid, lengths 10/9 and 201/200")
    for n in range(1,10):
        G = gram(n)
        T = [[P[i+1]*(i==j)-P[i-1]*(i==j+1) for j in range(n)] for i in range(n)]
        B = [[Q(P[j]*(j<=i),P[i]*P[i+1]) for j in range(n)] for i in range(n)]
        check(mm(T,B)==eye(n) and mm(B,T)==eye(n),"finite triangular inverse")
        A = mm(tr(T),T)
        A[-1][-1] += P[n-1]**2
        check(A==G and inv(G)[0][0]==(1-Q(4,sum(p*p for p in P[:n+1])))/9,"endpoint")
        J = inv(G)+[[0]*n]
        L = mm(gram(n+1),J)
        check(L[:n]==eye(n) and mm(inv(gram(n+1)),L)==J and L[-1][-1]<0,"Green lift")
        if n==1:
            check(L==[[1],[Q(-10,13)]],"not order preserving")
    # Unit weights at a=3, ℓ=(0,4) and a=1, ℓ=(0,4/3) are not a fixed-ℓ comparison.
    # Use ℓ=(0,12) instead, and Pythagorean triples (5,12,13), (9,12,15).
    for a,b in [(5,13),(9,15)]:
        W = [[Q(1,a),0],[0,Q(1,b)]]
        Z = mm(mm(W,gram(2)),W)
        check(det(Z)==Q(det(gram(2)),(a*b)**2),"det Z")
        check(positive([[v-C*(i==j)/b**2 for j,v in enumerate(row)] for i,row in enumerate(Z)]),"Z floor")
    print("T B = I, endpoint term, prefix inverse, Green lift and weighted determinant PASS. L(1)=(1,-10/13).")


def disk_certificate():
    """Euler transformation at a rational center. Unit-roundoff budget in the report."""
    U,K = 1<<100,300

    def mul(a,b):
        x,y = a
        z,w = b
        return ((x*z-y*w)//U,(x*w+y*z)//U)

    def expc(x,y):
        a = (x>>14,y>>14)
        r = U,0
        for j in range(15,0,-1):
            z,w = mul(a,r)
            r = U+z//j,w//j
        for _ in range(14):
            r = mul(r,r)
        return r

    def log(n,d):
        return sum(2*U*(n-d)**k//(k*(n+d)**k) for k in range(1,81,2))

    def add(a,b):
        return a[0]+b[0],a[1]+b[1]

    s = (97387531176197*U//10**14,3715635476605551*U//10**14)
    a = b = c = (0,0)
    rem = 1<<K
    for i in range(K):
        rem -= comb(K,i)
        coef = (rem*(-1)**i*U)>>K
        k = (i+1).bit_length()-1
        t = -k*log(2,1)-log(i+1,1<<k)
        u = mul((coef,0),expc(*mul(s,(t,0))))
        a = add(a,u)
        v = mul(u,(t,0))
        b = add(b,v)
        c = add(c,mul(v,(t,0)))
    f = add(a,mul((-s[0],-s[1]),b))
    d = mul((-s[0],-s[1]),c)
    check(10*a[0]>4*U and sum(map(abs,f))*10**11<U and abs(d[0])>25*U,"Euler values")
    check(9*U<4*81*3**81 and 100*3**60*10**55 < 2**K,"Euler and log error")
    check(2*U < 64**16*prod(range(1,17)) and 100*4**14 < 10**11, "Horner and squaring")
    check(300*40*100*10**11*10**12 < U, "accumulated scaled error")
    r = Q(1,10**8)
    check(Q(1,10**10)+3_000_000*r*r/2 < 24*r and 1801*r < Q(39,100), "Rouche")
    print("E.1(ii) FALSE: eta-s*eta' has one zero in radius 10^-8 about 0.97387531176197+37.15635476605551i, eta nonzero.")
def controls():
    # Independent Sturm checks for selected finite eigenvalues.
    for n,k,x in [(8,1,"6.88296"),(10,1,"6.838466267024652"),(10,2,"21.585797165420"),
                  (5000,1,"6.792337852003778"),(5000,2,"20.675647461513")]:
        counts = []
        for sign in (-1,1):
            z = Q(x)+Q(sign,2*10**len(x.split(".")[1]))
            A,D = z.numerator,z.denominator
            u,v,count = 0,1,0
            for j in range(n):
                p,q = P[j:j+2]
                w = (D*(p*p+q*q)-A)*v-(D*q*P[j-1])**2*u
                check(w!=0,"nonzero minor")
                count += (w<0)!=(v<0)
                u,v=v,w
            counts.append(count)
        print("Sturm",n,k,x,counts)
    ps = primes_up_to(620000)
    trace = cap = 0
    for i in range(50000):
        cap += ps[i]**2
        trace += (10**20*cap)//(ps[i]*ps[i+1])**2
        if i+1 in (10,100,1000,10000,50000):
            print("trace",i+1,trace//10**8)
    # Gram monotonicity in the minimum need not imply matrix order.
    # Even diagonal positive amplification can lower a fixed-vector energy.
    G = gram(2)
    check(dot([1,3],mv(G,[1,3]))>dot([2,3],mv(G,[2,3])),"congruence null")
    check(positive([[v-C*(i==j) for j,v in enumerate(row)] for i,row in enumerate(G)]),"floor")
    # Finite countermodels for the bridge logic.
    for goal,a,b in product((False,True),repeat=3):
        check((not (a and b)) or (((not a) or (not b) or goal)==goal),"transfer premise")
    check([x*0 for x in range(2)]==[0,0] and 1 not in {0},"zero target map")
    check(0<Q(1,2)<1 and 0*1+0*Q(1,2)+1==1,"unobserved sector")
    print("Finite controls: strict diagonal rescaling need not order forms. Implication, zero map and missed level PASS.")
controls()
