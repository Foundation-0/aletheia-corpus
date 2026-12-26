"""Replay both supplements, then cross-check using different representations."""

import json
import runpy
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def data(name):
    return json.loads((ROOT / name).read_bytes())


def pell():
    # Direct Pell squares and uniform Rickert orders by row, no search for k_0.
    t = [1, 5]
    for _ in range(100):
        t.append(6*t[-1]-t[-2])
    A = [x*x-1 for x in t]
    survivors = []
    for l in range(5, 101):
        for j in range(3*l+3, 4*l):
            g = tuple(gcd(u,v) for u in (l,l+1) for v in (j,j+1))
            if sum(g) >= max(8*l-2*j+7, 2*j-6*l+3):
                survivors.append((l,j,g))
    require(survivors == [(6,21,(3,2,7,1))], "coarse survivor")
    require(gcd(A[6], A[21]) == 8*4241055, "exact gcd")
    require(200000*A[6]**4//(512*A[21]) == 5921781, "absolute cutoff")
    for leading, cap, bound in ((Q(1,4),2,".250001"), (Q(1,8),2,".125001"),
                                (Q(1,32),2,".031251"), (Q(15,512),10,".02930"),
                                (Q(13,2048),10,".00635")):
        require(leading + Q(cap,65918161**2-1) < Q(bound), "Taylor bound")
    rows = 0
    tested = 0
    for l,k in enumerate((20,6,5,5),1):
        m = 2*A[l]+1
        a2 = Q(100*m+143,400*(m-1))
        b = Q(27*m,128*(m-1))
        c2 = 432*Q(100*m+143,100*m)**2
        d = Q(32*m*m,27*(m*m-1))
        for n in range(1,A[l]//8+1):
            p = isqrt(8*n+1)
            if p*p != 8*n+1 or A[l]%(8*n):
                continue
            rows += 1
            require(m**(2*k-4) > (Q("3.08")*b*p*p)**2*a2*c2*(c2*d*d)**k,
                    "uniform order")
            q2 = Q("1.54")**2*a2*p**4*c2**k*m**(2*k+2)
            require(p*p*m*(A[-1]+1)>q2, "last index")
            for j in range(l+1,len(A)):
                if A[j]%(8*n) or p*p*m*(A[j]+1)>q2:
                    continue
                c = p*p*(A[l]//(8*n))
                d0 = p*p*(A[j]//(8*n))
                z = 8*(c*d0+n)+1
                require(isqrt(z)**2 != z, "triangular product")
                tested += 1
    require(rows == 21, "row count")
    print("uniform-order cross-check", rows, "rows", tested, "pairs")


def contacts(v, s, r):
    """All exact maximizers at radius r by integer endpoints in a common scale."""
    D = lcm(r.denominator, *(x.denominator for x in s))
    L = lcm(*v)
    M = D*L
    B = int(r*D)
    arcs = []
    for speed, phase in zip(v, s, strict=True):
        step = L//speed
        shift = int((phase % 1)*D)
        for k in range(-1, speed+2):
            c = k*D-shift
            arcs.append(((c-B)*step, (c+B)*step))
    found = set()
    right = -10*M
    for a,b in sorted(arcs):
        if a > right:
            require(a <= 0 or right >= M, "uncovered segment")
        if a == right and 0 <= a < M:
            found.add(Q(a,M))
        right = max(b,right)
    require(right >= M and found, "radius not attained")
    return sorted(found)


def shifted(ma):
    rows = data("shifted.json")
    polished = data("near.json")
    endpoints = data("endpoints.json")
    ma_file = "slr_n64_n66_lean4_certs.json"
    require(sha256((ROOT/ma_file).read_bytes()).hexdigest() ==
            "ecf8e28e0f087c4fb5ce9ab5e8e70e63640233aa596e337dfee52334e71b8e4c",
            "Ma file")
    seeds = {row["n"]:row for row in data(ma_file)["certificates"]}
    require([r["n"] for r in rows] == [63,64,65,66,67,79,80,82,83], "sizes")
    for row, sol in zip(rows,polished,strict=True):
        n,v = row["n"],row["speeds"]
        require(len(v)==len(set(v))==n and min(v)>0 and n==sol["n"], "speeds")
        s = [Q(a,row["den"]) for a in row["nums"]]
        g = Q(row["gamma"])
        require(g < Q(1,n+1) and contacts(v,s,g)==list(map(Q,row["times"])), "seed")
        if n in seeds:
            seed = seeds[n]
            require(seed["speeds"]==v and seed["shift_num"]==row["nums"] and
                    seed["shift_den"]==row["den"]==10000, "Ma original phases")
            require(dict(zip(v,row["nums"],strict=True)) ==
                    dict(zip(sorted(set(v)-{3,9})+[3,9],ma["NUMS"][n],strict=True)),
                    "Ma phases in profile")
            for point in endpoints[str(n)]:
                t = list(map(Q,point["s"]))
                x,y = Q(point["x"]),Q(point["y"])
                require(max(abs(a-b) for a,b in zip(t,s,strict=True))<=x, "box")
                require(contacts(v,t,y), "profile endpoint cover")
        t = list(map(Q,sol["s"]))
        r = Q(sol["r"])
        require(r < g and contacts(v,t,r), "improvement")
        cycle = sol["cycle"]
        require(len(cycle) >= 2 and len(set(i for i,*_ in cycle)) == len(cycle), "cycle")
        eps = Q(1,20000)
        for pos,(i,j,k,h) in enumerate(cycle):
            require(j == cycle[(pos+1)%len(cycle)][0] and 0 <= i < n, "cycle links")
            x = (k+r-t[i])/v[i]
            require(x == (h-r-t[j])/v[j] and eps < r < Q(1,2)-eps, "touch")
            for idx,u in enumerate(v):
                if idx in (i,j):
                    continue
                z = u*x+t[idx]
                require(abs(z-round(z)) >= r+eps*(1+Q(2*u,v[i]+v[j])), "clearance")
        print(n, "seed", g, "maximizers", len(row["times"]), "local minimum", r)


if __name__ == "__main__":
    runpy.run_path(str(ROOT/"check_inert.py"), run_name="__main__")
    ma_scope = runpy.run_path(str(ROOT/"check_ma_profile.py"), run_name="__main__")
    pell()
    shifted(ma_scope)
