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
    # Use ℓ=(0,12), and Pythagorean triples (5,12,13), (9,12,15).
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


def arithmetic():
    """Outward-rounded log intervals, finite ray, mod-2 kernels, height audit."""
    from bisect import bisect_right
    from math import gcd, isqrt

    scale = 10**19
    terms = 20
    # 2 atanh(z) on [0,1/3]. Each floor costs < 1 scaled unit.
    check(9 * scale < 4 * (2 * terms + 1) * 3**(2 * terms + 1), "log series tail")

    def log_part(a, b):
        u, v = a-b, a+b
        x, y = u*u, v*v
        total = 0
        for k in range(1, 2*terms, 2):
            total += (2*scale*u)//(k*v)
            u *= x
            v *= y
        return total

    l2 = log_part(2, 1)

    def log_iv(n):
        e = n.bit_length() - 1
        lo = l2*e + log_part(n, 1 << e)
        return lo, lo+(terms+1)*(e+1)

    def lo(n):
        return Q(log_iv(n)[0], scale)

    def hi(n):
        return Q(log_iv(n)[1], scale)

    # Machin's identity, alternating bounds. Euler's constant by integral test.
    def atan_sum(n, m):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(m))

    check(16*atan_sum(5, 6)-4*atan_sum(239, 3) > Q(314159, 100000), "pi lower")
    n = 8192
    hn = sum(scale//j for j in range(1, n+1))
    gmin = Q(hn, scale)-hi(n)-Q(1,n)
    gmax = Q(hn+n, scale)-lo(n)
    lp = lo(2*314159)-hi(100000)
    kmax = 2+gmax-lp-lo(2)
    vmax = -2*gmin-2*lp-25*lo(2)+6*hi(3)+10*hi(5)
    check(kmax < Q(47,1000) and vmax < Q(54,100) and 47*54 < 16**2*10,
          "RH zero sums K,V and sqrt(KV) < 0.16")
    check(Q(14142,10000)**2 < 2 and Q(17321,10000)**2 > 3 and
          2*(2*14142-10000-17321) > 1900, "square term > 0.19")
    check(Q(6,5)**4 > 2 and Q(4,3)**4 > 3 and 1+2*Q(6,5)+Q(4,3) < 5 and
          (19-16)*16 > 47, "RH tail positive for X >= 16^4")

    # Prefix sums of rigorous upper bounds on (log r)/r.
    limit = 200000
    sieve = bytearray([1])*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [p for p in range(2, limit+1) if sieve[p]]
    stop = bisect_right(primes, 2*16**4)
    check(3*primes[stop] <= 2*limit, "prime cutoff includes entire final tent")
    s0, s1 = [0], [0]
    for p in primes:
        weight = (log_iv(p)[1]+p-1)//p
        s0.append(s0[-1]+weight)
        s1.append(s1[-1]+p*weight)
    lower_C = log_iv(27)[0]-log_iv(16)[1]
    for j,p in enumerate(primes[:stop+1], 1):
        i = bisect_right(primes, p//2)
        k = bisect_right(primes, 3*p//2)
        upper_U = 2*(s1[j]-s1[i])-p*(s0[j]-s0[i])+3*p*(s0[k]-s0[j])-2*(s1[k]-s1[j])
        check(p*lower_C > upper_U, "prime-center inequality")
    dmin = 3*(lo(27)-hi(16))-hi(2)/2-hi(3)
    dmax = 3*(hi(27)-lo(16))-lo(2)/2-lo(3)
    check(dmin > 0 and 6*Q("0.050850816057")**2 < dmin**2 <= dmax**2 <
          6*Q("0.050850816058")**2, "upward-rounded mu(3)")
    print(f"RH finite only: {stop+1} centers through {primes[stop]} pass; mu(3)<0.050850816058."
          " Analytic tail constants checked; tail argument assumes RH.")

    pts = [(4,3),(5,-2),(6,-1),(8,7)]
    check(all(y*y+x*y == x**3-x*x-79*x+289 for x,y in pts), "curve points")
    kern, trace = {}, {}
    for p in primes[1:]:
        if p > 3500:
            break
        roots = {}
        for t in range(p):
            roots.setdefault((t*t)%p, []).append(t)
        disc = [(4*x**3-3*x*x-316*x+1156)%p for x in range(p)]
        trace[p] = p-sum(len(roots.get(d,())) for d in disc)
        if p > 493:
            continue

        def add(A, B):
            if A is None or B is None:
                return A if B is None else B
            x,y = A
            u,v = B
            if x != u:
                m = (v-y)*pow(u-x,-1,p)%p
            elif (y+v+x)%p == 0:
                return None
            else:
                m = (3*x*x-2*x-79-y)*pow(2*y+x,-1,p)%p
            z = (m*m+m+1-x-u)%p
            return z, (m*(x-z)-y-z)%p

        doubles = {None}
        for x,d in enumerate(disc):
            for t in roots.get(d,()):
                A = (x, (t-x)*((p+1)//2)%p)
                doubles.add(add(A,A))
        sums = [None]
        for x,y in pts:
            sums += [add(A,(x%p,y%p)) for A in sums]
        kern[p] = {m for m,A in enumerate(sums) if A in doubles}
    check(kern[17] == {0,1,14,15} and kern[29] == {0,6,10,12}, "actual mod-p kernels")
    check(trace[17]*trace[29] == 36 and (trace[17]**2-17)*(trace[29]**2-29) == 133, "Hecke")
    first = {}
    for n in range(1,494):
        kernel = set(range(16))
        for p,K in kern.items():
            if n%p == 0:
                kernel &= K
        first.setdefault(5-len(kernel).bit_length(), n)
    check([first[r] for r in range(5)] == [1,5,17,85,493], "first detection")
    prod = Q(4,2)  # p=2, singular cubic including the singular point and infinity
    for p,ap in trace.items():
        prod *= Q(p+1-ap,p)
    check(prod*10**6//1 == 9012572081, "finite BSD product")
    print(f"BSD actual mod-p reductions: K17/K29 and m0..4 pass. P(3500) incl. 2, floor(10^6 P)={prod*10**6//1}")

    # Degree-seven Bezout certificates. Coefficients in ascending a-power.
    f,g = [7108,-2312,158,0,1], [1156,-316,-3,4,0]
    D = 468892
    certs = [(0,[5065,24,-48,0,-30738,1580,3,12]),
             (7,[-1479254592,168572080,35426656,468892,9095624256,-1508676208,-67306752,-8856664])]
    for r,c in certs:
        for k in range(8):
            check(sum(c[4*i+j]*poly[k-j] for i,poly in enumerate((f,g)) for j in range(4)
                      if 0 <= k-j <= 4) == D*(k == r), "duplication Bezout")
        check(max(sum(map(abs,v)) for v in (c,f,g)) < Q(8,3)**24, "duplication defect < 24")

    def height_interval(x):
        a,b = x.numerator,x.denominator
        for _ in range(8):
            a,b = (a**4+158*a*a*b*b-2312*a*b**3+7108*b**4,
                   4*a**3*b-3*a*a*b*b-316*a*b**3+1156*b**4)
            h = gcd(gcd(a,D),b)
            a,b = a//h,b//h
        k = max(abs(a),abs(b)).bit_length()
        return ((k-1)*lo(2)-8)/(2*4**8), (k*hi(2)+8)/(2*4**8)

    G = [[588241,-83813,108335,62],[-83813,601313,27516,-237953],
         [108335,27516,491856,-213130],[62,-237953,-213130,756377]]
    for i,(x,y) in enumerate(pts):
        for j,(u,v) in enumerate(pts[:i+1]):
            if i == j:
                l,h = height_interval(x)
            else:
                def sum_h(t):
                    m = Q(y-t,x-u)
                    return height_interval(m*m+m+1-x-u)
                a,b = sum_h(v)
                c,d = sum_h(-u-v)
                l,h = (a-d)/4,(b-c)/4
            tol = 70 if i == j else 40
            check(G[i][j]-tol < 10**6*l <= 10**6*h < G[i][j]+tol, "height interval")
    # G0 > 0.1 I via Sylvester. Max row error < 190e-6 < 0.1/500.
    A = [[Q(G[i][j],10**6)-Q(i==j,10) for j in range(4)] for i in range(4)]
    for i in range(4):
        check(A[i][i] > 0, "G0 > 0.1 I")
        for j in range(i+1,4):
            for k in range(i+1,4):
                A[j][k] -= A[i][k]*A[j][i]/A[i][i]
    print("BSD eight duplications: half-height convention; ||G-G0||_2 < 190/10^6, both relative bounds pass.")


def finite():
    # Coordinates are (2x, 2y/sqrt(3)) in the affine plane, with r0=1.
    vec = [[2,0],[-1,1],[-1,-1]]
    ip = lambda a,b: Q(a[0]*b[0]+3*a[1]*b[1],4)
    check(list(map(sum,tr(vec)))==[0,0],"triad")
    check([[ip(a,b) for b in vec] for a in vec]==
          [[Q(3*(i==j)-1,2) for j in range(3)] for i in range(3)],"triad Gram")
    for v in vec:
        check([ip([x+y for x,y in zip(v,w)],[x+y for x,y in zip(v,w)])
               for w in vec]==[4 if w==v else 1 for w in vec],"second intersection")
    lo,hi = Q(1051118718068,10**12),Q(1051118718069,10**12)
    check(0<(22*lo-3)**2<405<(22*hi-3)**2,"gamma star")
    check([sum(x*x for x in P[:k]) for k in (2,3)]==[13,38] and
          2*Q(4,13)-3*Q(-6,13)==2 and -5*Q(4,13)==Q(-20,13),"contact")
    chars = {pow(3,i,16)*(-1)**j%16:(i,j) for i in range(4) for j in range(2)}
    check(sorted(chars)==list(range(1,16,2)) and chars[9]==(2,0),"U16")
    rows = [[(a*i+2*b*j)%4 for _,(i,j) in sorted(chars.items())]
            for a in range(4) for b in range(2)]
    for u,v in product(rows,repeat=2):
        freq = Counter((x-y)%4 for x,y in zip(u,v))
        check((freq[0]-freq[2],freq[1]-freq[3])==(8*int(u==v),0),"complex Gram")
    real = [r for r in rows if all(x%2==0 for x in r)]
    check(len(real)==4 and [2*i+1 for i in range(8) if all(r[i]==0 for r in real)]==[1,9],"kernel")
    W = lambda n: [[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)]
    for n in (8,16):
        check(mm(tr(W(n)),W(n))==eye(n,n),"Walsh Gram")
    print("Triad, gamma enclosure, contact, U(16) complex Gram, real common kernel {1,9}, W8/W16 PASS")
    spans = {frozenset([0])}
    for a in range(1,16):
        spans |= {S|{x^a for x in S} for S in spans}
    counts = [sum(len(s)==2**d for s in spans) for d in range(5)]
    mu = {}
    for s in sorted(spans,key=len):
        mu[s] = -sum(mu[t] for t in mu if t<s) if len(s)>1 else 1
    check(counts==[1,15,35,15,1] and
          all(m==[1,-1,2,-8,64][len(s).bit_length()-1] for s,m in mu.items()),"Moebius")
    coeff = [0]+[-i for i in range(1,16)]
    means = mv(W(16),coeff)
    check(min(means[1:])>means[0] and dot(means,W(16)[15])==16*coeff[15],"contrast")
    T = [[(w>>j)&1 for j in range(4)] for w in range(16)]
    interaction = [[-Q(means[(1<<i)^(1<<j)]-means[1<<i]-means[1<<j]+means[0],4)
                    for j in range(4)] for i in range(4)]
    check(interaction==mm(tr(T),[[-coeff[i]*x for x in row] for i,row in enumerate(T)])
          and positive(interaction),"signed interaction sample")
    rho = Q(4,10**9)
    check(Q(976,10**17)+26050*rho**4/(1-rho**2)<689*rho*rho,"packet")
    check(2*Q(1,10**36)<Q("5.557e-36") and 690*24>Q("16541.58") and
          0<Q(1,690*10**36)<rho**2,"order-two polynomial with four zeros in disk")
    G0 = [[588241,-83813,108335,62],[-83813,601313,27516,-237953],
          [108335,27516,491856,-213130],[62,-237953,-213130,756377]]
    gap = [[10**9*(i==j)*5-4509*x for j,x in enumerate(row)] for i,row in enumerate(G0)]
    check(det(G0)//10**14==940228173,"G0 proxy regulator")
    check(positive(G0) and positive(gap),"G0 and 4500000000 times enclosure slack")
    print("67 sectors, Moebius, binary contrast/interaction sample, packet inequality and G0 strict upper PASS")
    print("  scaled slack leading minors", *[det([r[:i] for r in gap[:i]]) for i in range(1,5)])
    check(det(gram(8))*(Q(1,20)/Q(113,16))**8>Q(1,10),"TeX 797 log determinant impossible")
    radii2 = prod(4+Q(j,4)**2 for j in (1,3,5,7))
    check(det(gram(4))==2293200 and radii2==Q(47720465,65536) and
          det(gram(4))/(Q("0.094023")*radii2)>31000,"TeX 1280 determinant impossible")
    check(positive([[x-7*(i==j) for j,x in enumerate(row)] for i,row in enumerate(gram(4))])
          and Q(112,113)>Q("0.98345"),"TeX 1767 minimum impossible")
    print("Tables TeX 797,1280,1767 fail: det Z8>1/10, det R4>31000, Hodge minimum>112/113")
    for n in range(1,51):
        s = n*n+(n+1)**2
        check(gcd(n*(n+1),s)==1 and (n+1)**2+(n+2)**2==s+4*(n+1),"capacities")
    for m in range(2,9):
        for k in range(1,m+1):
            fam = list(combinations(range(m),k))
            check(all(set(s).issubset(t)==(s==t) for s,t in product(fam,repeat=2)),"intersection")
            check(len({sum(Q(1,P[i]) for i in s) for s in fam})==comb(m,k),"receipt nodes")
    x = [Q(1,p) for p in P[:3]]
    V = [[z**j for z in x] for j in range(3)]
    check(mv(V,[4,-9,5])==[0,0,Q(1,5)],"condition obstruction")
    x = [Q(1,P[i])+Q(1,P[j]) for i,j in combinations(range(4),2)]
    weights = [-2,1,4,-1,3,2]
    k = len(x)
    moments = [dot(weights,[z**j for z in x]) for j in range(2*k)]
    V = [[z**j for z in x] for j in range(k)]
    H = [moments[j:j+k] for j in range(k)]
    check(det(V)==prod(b-a for a,b in combinations(x,2)) and
          det(H)==prod(weights)*det(V)**2,"Hankel Vandermonde")
    rec = mv(inv(H),[-t for t in moments[k:]])
    check(all(z**k+sum(c*z**j for j,c in enumerate(rec))==0 for z in x) and
          mv(inv(V),moments[:k])==weights,"Prony reconstruction")
    def pascal(a):
        return [[comb(i,j)*a**(i-j) if j<=i else 0 for j in range(k)] for i in range(k)]
    a,b = Q(3,7),Q(-5,11)
    check(det(pascal(a))==1 and mm(pascal(a),pascal(b))==pascal(a+b) and
          mv(pascal(a),moments[:k])==[dot(weights,[(z+a)**j for z in x]) for j in range(k)],"Pascal")
    check(dot([1,-1,0],[1,Q(1,4),1])==Q(3,4) and
          dot([1,-1,0],[1,Q(1,2),1])==Q(1,2),"unequal Hodge weights")
    print("Hodge all M=2..8: product intersections/nodes PASS, signed d=6 Prony + Pascal PASS")
    print("  raw V(3,1)*(4,-9,5)=(0,0,1/5), weighted orthogonality fails by 3/4")


def networks_and_flows():
    def response(n,edges):
        L = eye(n,0)
        for i,j,r in edges:
            g = Q(1,r)
            L[i][i] += g
            L[j][j] += g
            L[i][j] -= g
            L[j][i] -= g
        B = [row[2:] for row in L[:2]]
        cost = mm(mm(B,inv([r[2:] for r in L[2:]])),tr(B))
        return [[L[i][j]-cost[i][j] for j in range(2)] for i in range(2)]
    R = r = Q(1)
    for _ in range(12):
        for n,edges,w in [(4,[(0,1,1),(0,2,1),(2,3,R),(3,1,1)],(2+R)/(3+R)),
                          (3,[(0,2,1),(2,1,1),(2,1,r)],1+r/(1+r))]:
            check(response(n,edges)==[[1/w,-1/w],[-1/w,1/w]],"Schur response")
        R,r = (2+R)/(3+R),1+r/(1+r)
    # Verify x(Cx+D)=Ax+B coefficientwise at x=a+b sqrt(q).
    for a,b,q,A,B,C1,D in [(-1,1,3,1,2,1,3),(Q(1,2),Q(1,2),5,2,1,1,1)]:
        check(C1*(a*a+b*b*q)+(D-A)*a-B==0 and 2*C1*a*b+(D-A)*b==0,"fixed point")
    verify_ladders()
    print("Schur response: 24 graphs and both irrational fixed points PASS")
    print("Jacobi inertia 0,1,1,2: 6.0511253608471 < gap < 6.0511253608473. Strict u=0 FAIL.")
    print("1024-step ladder bounds plus tails PASS: Matthews 4.08680968255/4.05825, harmonic 3.52294/3.45054")
    B = [[2,3,0],[3,5,0],[0,0,1]]
    G = mm(tr(B),B)
    check(det(B)==1 and G==[[13,21,0],[21,34,0],[0,0,1]] and
          mv(B,[5,-3,0])==[1,0,0],"unimodular minimum")
    for n in product(range(-2,3),repeat=3):
        if any(n):
            v = mv(G,n)
            q = dot(n,v)
            proj = [[(i==j)-Q(v[i]*n[j],q) for j in range(3)] for i in range(3)]
            check(q>=1 and mv(tr(proj),n)==[0,0,0] and mm(proj,proj)==proj and
                  mm(tr(proj),inv(G))==mm(inv(G),proj),"Leray")
    # Quadrature over X,Z=2Y in quarter turns. Frequencies in each variable <=3.
    sin = [0,1,0,-1]
    totals = [0,0,0]
    for i,j in product(range(4),repeat=2):
        a,b,s = sin[j],sin[(i+1)%4],sin[(i+j)%4]
        w = [-2*a,-b,-5*s]
        du = [[2*s,4*s,0],[-s,-2*s,0],[b,-2*a,0]]
        dw = [[0,-4*sin[(j+1)%4],0],[sin[i],0,0],
              [-5*sin[(i+j+1)%4],-10*sin[(i+j+1)%4],0]]
        totals[0] += dot(w,w)
        totals[1] += sum(dot(row,row) for row in dw)
        totals[2] += dot(w,mv(du,w))
    check([Q(x,16) for x in totals]==[15,71,Q(3,2)],"torus Fourier means")
    x = [5,1]
    Dx = [5,26]
    loss = dot(Dx,mv(gram(2),x))
    check(dot(Dx,x)==51 and loss==-141 and -2*(loss+2*dot(x,x))==178,"area-weighted obstruction")
    check(positive([[v-(i==j)*C for j,v in enumerate(row)] for i,row in enumerate(gram(2))]),
          "unitary repair")
    print("GL3 det=1, min=1, 124 Leray checks, means 15,71,3/2 PASS")
    print("NS equal-angle counterexample: Omega=51, x^T D G x=-141, Omega'=178 > 0")
    delta,chi,a,e = Q(1,1000),10**16,Q(1,10**17),Q(1,100)
    check((1-2*a*a)/(2*a)>chi and 40*delta+480/(chi*delta**4)<Q(9,100) and
          (Q(1,20)-e)/(1+e)-((Q(1,6)+e)/(1-e))**2>0 and
          Q(3,4)*Q(1,15)-Q(1,6)**2==Q(1,45),"strong coupling sign")
    print("SU(2) covariance: rational strong-coupling error bounds PASS, limiting covariance +1/45")


def verify_ladders():
    """SU(2), TeX 1935–1965. Rational intervals for infinite one-face inertia and terminal gluing."""
    from math import isqrt

    def atan_bounds(b):
        lo = sum(Q((-1)**i, (2*i+1)*b**(2*i+1)) for i in range(18))
        return lo, lo + Q(1, 37*b**37)

    f, F = atan_bounds(5)
    g, G = atan_bounds(239)
    p = Q(3141592653589793238462, 10**21)
    P = p + Q(1, 10**21)
    check(p < 16*f-4*G < 16*F-4*g < P, "Machin alternating-series enclosure")
    kl, kh, tl, th = 8*p/13, 8*P/13, 13/(4*P), 13/(4*p)
    check(0 < tl < th < kl < kh, "one-face 0 < t < kappa")
    check(0 < Q(1, 3*kh) - 1/(5*kl-2*th), "one-face Schur margin per u^2")
    # At zero strength the matrix is diagonal and the proposed strict lower bound is exact.
    diagonal = [kl*n*(n+2) for n in range(3)]
    check(diagonal[0] < diagonal[1] < diagonal[2] and diagonal[1]-diagonal[0] == 3*kl,
          "one-face strict inequality fails at u=0")

    def inertia(e):
        # Shift off 2t I. Schur elimination of n>=8 costs at most this positive correction.
        a, b = 0, th**2/(80*kl-2*th-e)
        if b <= 0:
            raise ValueError("nonpositive tail denominator")
        neg = 0
        for n in range(7, -1, -1):
            lo, hi = n*(n+2)*kl-e-b, n*(n+2)*kh-e-a
            if lo > hi or lo*hi <= 0:
                raise ValueError("ambiguous Jacobi pivot")
            neg += int(hi < 0)
            q = [v*v/d for d in (lo, hi) for v in (tl, th)]
            a, b = min(q), max(q)
        return neg

    trials = [Q(k, 10**13) for k in (-1810127050945, -1810127050944,
                                      58701126557527, 58701126557528)]
    check([inertia(e) for e in trials] == [0, 1, 1, 2], "one-face infinite Jacobi inertia")
    a0, b0, a1, b1 = trials
    first = Q("6.05112536084")
    check(first < a1-b0 < b1-a0 < Q("6.05112536085"), "one-face certified gap enclosure")

    # Rounding down at each recurrence. Isqrt supplies the lower square root
    # and its successor supplies the upper, in units of 10^(-24).
    scale = 10**24

    def down(z):
        return Q((z*scale)//1, scale)

    def root(z):
        return Q(isqrt((z*scale**2)//1), scale)

    def lower(a, b, v):
        return down((a+b-root((a-b)**2+4*v*v)-Q(1, scale))/2)

    N = 1024
    ps = [2] + [j for j in range(3, 8200, 2)
                if all(j % q for q in range(3, isqrt(j)+1, 2))]
    check(ps[N-1] == 8161, "ladder tail start")
    for harmonic, uniform, target in ((False, False, "4.08680968255"),
                                      (False, True, "4.05825"),
                                      (True, False, "3.52294"),
                                      (True, True, "3.45054")):
        L = 3*kl if uniform else first
        bound = Q(target)
        prefix = L
        for j in range(2, N+1):
            w = Q(1, j) if harmonic else Q(13, ps[j-1]**2 + ps[j]**2)
            upper = w*th
            d = lower(9*kl/4, 6*kl-2*upper, upper)
            gain = 0 if uniform else (root(9*kh**2+4*(w*tl)**2)-3*kh)/2
            L = down(lower(L, d, upper)+gain)
            prefix = min(prefix, L)
        tail = th**2/N if harmonic else (13*th/2)**2/(6*ps[N-1]**3)
        check(prefix > bound and d > L and L-tail/(d-L) > bound,
              ("harmonic" if harmonic else "Matthews") +
              (" uniform" if uniform else " full") + " fixed-spacing gap > " + target)


def full_ray():
    """Directed lower bounds for p*C-U_p via integer log(r)/r and sliding tents."""
    from array import array
    from itertools import compress
    cap = 150_000_000
    odd = bytearray([1]) * (cap // 2)
    odd[0] = 0
    for i in range(3, isqrt(cap) + 1, 2):
        if odd[i // 2]:
            k = i*i // 2
            odd[k::i] = bytes((len(odd)-1-k)//i + 1)
    P = array("I", [2])
    P.extend(compress(range(1, cap, 2), odd))
    del odd
    S, B = 1 << 80, 4096

    def base_log(t):
        # 30 downward-rounded terms of 2 atanh(t/(2B+t)), t<=B.
        return sum((2*S*t**j)//(j*(2*B+t)**j) for j in range(1,60,2))

    table = [base_log(t) for t in range(B+1)]
    check(9*S < 4*61*3**61 and 4*S < 7*(2*B)**7, "log remainders")
    def weight(p):
        k = p.bit_length()-1
        m = (B*p) >> k
        num, den = B*p-(m << k), B*p+(m << k)
        # residual z=num/den < 1/(2B). 2(z + z^3/3 + z^5/5).
        z = S*num//den
        zz = z*z >> 80
        rem = 2*z + (2*z*zz//3 >> 80) + (2*z*zz*zz//5 >> 160)
        return (k*table[B]+table[m-B]+rem)//p

    # k<=27. Each log table entry misses by <31, residual by <16.
    # Thus S log(p)/p is in [weight(p), weight(p)+1024].
    weights = [weight(p) for p in P]
    C = 9*weights[1]-8*(weights[0]+1024)
    a = b = l_sum = l_moment = r_sum = r_moment = 0
    counts = [0]*10
    best = [None, None]
    for i,p in enumerate(P):
        if p > 100_000_000:
            break
        counts[p//10_000_000] += 1
        while b < len(P) and 2*P[b] < 3*p:
            w = weights[b]+1024
            r_sum += w
            r_moment += P[b]*w
            b += 1
        w = weights[i]+1024
        l_sum += w
        l_moment += p*w
        r_sum -= w
        r_moment -= p*w
        while 2*P[a] <= p:
            w = weights[a]+1024
            l_sum -= w
            l_moment -= P[a]*w
            a += 1
        lower = p*(C+l_sum-3*r_sum) - 2*(l_moment-r_moment)
        if lower <= 0:
            raise ArithmeticError(f"unresolved tent at {p}")
        idx = int(p >= 5)
        if best[idx] is None or lower*lower*best[idx][1] < best[idx][0]*p:
            best[idx] = (lower*lower,p)
    check(sum(counts)==5_761_455 and P[sum(counts)-1]==99_999_989, "prime coverage")
    print("RH all 10^8 centers PASS, deciles", *counts)
    for num,p in best:
        floor = isqrt(num*10**24//(2*p*S*S))
        print("  min certified lower margin in group at p =",p,"scaled >= ",floor,"/ 10^12")
    check(best[0][1]==3 and best[1][1]==17 and floor==85761848265,"tent minimum lower bounds")
    # An upper enclosure for the true margin at 17 using the same directed error.
    c_hi = 9*(weights[1]+1024)-8*weights[0]
    high = 17*c_hi-sum((17-2*abs(r-17))*weights[i] for i,r in enumerate(P[:10]) if 17>2*abs(r-17))
    check(0<high and high**2*10**20<34*S*S*857618483**2,"upward-rounded mu(17)")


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
        check(counts==[k-1,k],"Sturm bracket")
        print("Sturm N,level,rounded value,inertias",n,k,x,counts)
    ps = primes_up_to(620000)
    trace = cap = 0
    rounded = {10:2506983422,100:2904332797,1000:3065001816,10000:3150126924,50000:3189313371}
    for i in range(50000):
        cap += ps[i]**2
        trace += (10**20*cap)//(ps[i]*ps[i+1])**2
        if i+1 in (10,100,1000,10000,50000):
            check(abs(trace-rounded[i+1]*10**10)+i+1 < 5*10**9, "partial trace")
    print("All five partial Green traces pass through N=50000")
    # Gram monotonicity in the minimum need not imply matrix order.
    # Even diagonal positive amplification can lower a fixed-vector energy.
    G = gram(2)
    check(dot([1,3],mv(G,[1,3]))>dot([2,3],mv(G,[2,3])),"congruence null")
    check(positive([[v-C*(i==j) for j,v in enumerate(row)] for i,row in enumerate(G)]),"floor")
    # The coordinate map clX=0 cannot lift R=I. Testing rationals is unnecessary
    # since the composite has exactly the zero matrix for any symbolic scalar.
    check(mm([[0]],[[1]])!=eye(1),"image of zero")
    H = [[0,0,0],[0,Q(1,2),0],[0,0,1]]
    check(mv(H,[0,0,1])==[0,0,1] and mv(H,[0,1,0])==[0,Q(1,2),0],"missed level")
    check(Q(3,100)*16**2-Q(47,100)*16-Q(1,2*(16**4-1))>Q(15,100),"conditional bias at cutoff")
    print("Controls: matrix order can fail, zero cycle map misses identity, single probe misses level 1/2.")


def gauss(d,monomials):
    """A term is a bitmask of variables. The empty mask is 1, addition is XOR."""
    terms = set(monomials)
    active = (1<<d)-1
    pairs = 0
    while True:
        pair = next((m for m in terms if m.bit_count()==2),0)
        if not pair:
            break
        u = pair & -pair
        v = pair ^ u
        A = [m^u for m in terms if m!=pair and m&u]
        B = [m^v for m in terms if m!=pair and m&v]
        terms = {m for m in terms if not m&pair}
        for a in A:
            for b in B:
                terms.symmetric_difference_update([a|b])
        active ^= pair
        pairs += 1
    check(active.bit_count()==d-2*pairs,"pair dimension")
    value = 0 if terms-{0} else (-1 if 0 in terms else 1) << (d-pairs)
    return value,2*pairs


def binary_basis(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return list(basis.values())


def counting():
    tested = 0
    for d in range(5):
        masks = [m for m in range(1<<d) if m.bit_count()<=2]
        for f in range(1<<len(masks)):
            terms = [m for i,m in enumerate(masks) if f>>i&1]
            result,rank = gauss(d,terms)
            brute = sum((-1)**sum(x&m==m for m in terms) for x in range(1<<d))
            rows = [sum(m^u for m in terms if m&u and m!=u) for u in (1<<i for i in range(d))]
            check(rank==len(binary_basis(rows)) and result==brute,"Gauss rank and sign")
            tested += 1
    check([gauss(2,t)[0] for t in ([3],[3,1,2],[1],[])]==[2,-2,0,4],"affine signs")
    check(gauss(20,[3<<(2*i) for i in range(10)])==(1024,20),"rank 20")
    print("Gauss: all",tested,"quadratic Boolean polynomials d=0..4 vs sum and polar rank PASS, rank-20 case PASS")

    def population(n,edges):
        rows = [sum(1<<j for j,g in enumerate(edges) if i in g) for i in range(n)]
        check(all(1<=r.bit_count()<=3 for r in rows),"degree")
        states = {}
        for y in range(1<<len(edges)):
            occ = [(y&r).bit_count() for r in rows]
            if all(o%2 for o in occ):
                c = [o//2 for o in occ]
                check(2*sum(c)==3*y.bit_count()-n,"carry count")
                for i,row in enumerate(rows):
                    if row.bit_count()==3:
                        pair = row^(row&-row)
                        check(c[i]==int(y&pair==pair),"carry product")
                R = prod(P[i] for i,b in enumerate(c) if b)
                V = prod(prod(P[i] for i in e) for j,e in enumerate(edges) if y>>j&1)
                B = sum(P[i]**2 for i,b in enumerate(c) if b)
                check(V==prod(P[:n])*R**2 and (R==1 or (R>=30 and B>=38)),"V and excess")
                states[y] = (c,R,B)
        return states

    trip = [(1,5,6),(1,3,7),(1,4,8),(0,4,6),(2,4,6),(2,3,7),(2,5,7),(0,3,8)]
    states = population(9,trip)
    check(set(states)=={31,242} and all(r>1 for _,r,_ in states.values()),"tripartite NO")
    for i,j in combinations(range(3),2):
        check(any(all(len({e[k] for e in t})==3 for k in (i,j)) for t in combinations(trip,3)),
              "perfect pair projections")
    tri = population(3,[(0,1,2)]*3)
    check(len(tri)==4 and sum(c[0]==0 for c,_,_ in tri.values())==3,"nonaffine anchor")
    edges = [(0,1,2),(0,1,3),(0,2,4),(1,2,5)]
    orig = population(6,edges)
    check(list(orig)==[15] and orig[15][0][0]==1,"empty anchor")
    fixed = population(6,[tuple({0:3,3:0}.get(i,i) for i in e) for e in edges])
    u,R,B = fixed[15]
    check(u==[0,1,1,1,0,0] and (R,B)==(105,83) and dot(u,mv(gram(6),u))==126,"anchored optimum")
    H = [row[1:4] for row in gram(4)[1:4]]
    v = [1,Q(38,37),1]
    check(mv(H,v)==[Q(460,37),0,Q(4200,37)] and dot(v,mv(H,v))==Q(4660,37)
          and (1+Q(647,722))*v[1]**2==2 and 25+121>126,"weighted optimum")
    check(3*C/Q(113,16)>Q(28,10) and Q(74*16,113)>Q("2.9314"),"beta and weighted minimum")
    print("Tripartite parity masks 31,242, covers 0. Anchor sizes 3/4 and 0/1. Sharp carry 126, weighted 4660/37.")

    sat = [(i,j+4,i+8) for i in range(4) for j in range(4) if i!=j]
    pop = population(12,sat)
    check(len(pop)==32 and all(sum(c[i]==0 for c,_,_ in pop.values())==24 for i in range(12)),
          "row-copy anchor")
    check(sum(R==1 for _,R,_ in pop.values())==sum(all(i!=j for i,j in enumerate(p))
          for p in permutations(range(4)))==9,"permanent")
    y0 = min(pop)
    basis = binary_basis([y^y0 for y in pop])
    d = len(basis)
    check(d==5,"parity dim")

    def at(x):
        y = y0
        for i,b in enumerate(basis):
            if x>>i&1:
                y ^= b
        return pop[y][0]

    # Boolean Mobius inversion on the parity manifold. Project the 8 distinct rows.
    polys = []
    for j in range(8):
        truth = [at(x)[j] for x in range(1<<d)]
        for i in range(d):
            for x in range(1<<d):
                if x>>i&1:
                    truth[x] ^= truth[x^(1<<i)]
        polys.append({x for x,b in enumerate(truth) if b})
    total = 0
    for bits in range(256):
        t = set()
        for j,p in enumerate(polys):
            if bits>>j&1:
                t ^= p
        check(all(m.bit_count()<=2 for m in t),"quadratic")
        total += gauss(d,t)[0]
    check(total==9*256,"full character projector")

    def stats(states,m):
        k = (m+5)//4
        mass = lambda h: sum(Q(1,R**h) for u,R,B in states.values() if u[0]==0)
        Z = mass(k)
        return Z,mass(k+1)/Z,sum(Q(B,R**k) for u,R,B in states.values() if u[0]==0)/Z
    z,j,_ = stats(pop,12)
    z0,j0,m0 = stats(fixed,4)
    check(9<=z<10 and 0<z0<1 and j>=Q(4,5) and j0==Q(1,105) and m0==83 and
          4*j0<Q(1,6)<j/4,"J thresholds")
    print("J4-I4: parity=32 anchored=24 exact=9 via brute, permanent and 256 Gauss sums. YES/NO thresholds PASS")
    for b in (2,3):
        rows = []
        for i in range(b):
            a,h,c,x,z = range(5*i,5*i+5)
            rows.extend([(a,x,z),(a,x,z),(h,x,z),(c,a),(c,h),(c,(h+5)%(5*b))])
        edges = [tuple(i for i,row in enumerate(rows) if j in row) for j in range(5*b)]
        ring = population(6*b,edges)
        check(all(len(e)==3 for e in edges) and len(ring)==1<<(b+1) and
              sum(R==1 for _,R,_ in ring.values())==2**b+1,"ring")
    # Count 20 separated free bits by a generic live-row frontier and by the product rule.
    def dp(cols):
        last = {i:j for j,col in enumerate(cols) for i in col}
        states = {frozenset():1}
        for j,col in enumerate(cols):
            close = {i for i in col if last[i]==j}
            table = Counter()
            for s,val in states.items():
                for choice in (set(),set(col)):
                    if not s&choice and close<=s|choice:
                        table[(s|choice)-close] += val
            states = table
        return states.get(frozenset(),0)
    check(dp(sat)==9 and dp(trip)==0 and dp([(3*i,3*i+1,3*i+2) for i in range(20)
          for _ in range(2)])==1<<20,"frontier")
    print("Reconstructed rings B=2,3 and live-row DP including 20 independent pairs PASS (separate fixture)")


if __name__=="__main__":
    source_check()
    prime_spine()
    controls()
    disk_certificate()
    arithmetic()
    finite()
    networks_and_flows()
    counting()
    full_ray()
    print("PASS: all programmed checks, including expected counterexamples. No open problem inferred.")
