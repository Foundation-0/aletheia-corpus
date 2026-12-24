```python
import re, sys
from itertools import product
from pathlib import Path

def check(ok):
    if not ok:
        raise ValueError("verification failed")

def bit(z, i):
    return (z >> i) & 1

def run():
    src = Path(sys.argv[1]).read_text()
    block = src.split("def code : List Nat := [")[1].split("]")[0]
    codes = list(map(int, re.findall(r"\d+", block)))
    check(len(codes) == 64)
    X = range(16)
    edges = [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
    S = [[sum(bit(s,k)^bit(x,i)^bit(x,j)
              for k,(i,j) in enumerate(edges)) for x in X] for s in range(64)]
    check(all(sum(v) == 48 for v in S))
    D = {(u,x,t): sum(bit(u,i)^bit(x,i)^t for i in range(4))
         for u,x,t in product(X,X,range(2))}
    A = [[min(D[u,x,0],D[u,x,1]) for x in X] for u in X]
    check(all(sum(v) == 20 for v in A))
    B = {}
    for u,v,e in product(X,X,range(2)):
        w = [min(D[u,x,t]+D[v,x,r]+(e^t^r)
                 for t,r in product(range(2),repeat=2)) for x in X]
        good = all(bit(u,i)^bit(v,i)^e for i in range(4))
        check(sum(w) == 50 if good else sum(w) <= 44)
        B[u,v,e] = w
    for x in X:
        check(sum(A[u][x] for u in range(8)) == 10)
        check(sum(B[u,u,1][x] for u in range(8)) == 25)
    bad = 0
    for index,z in enumerate(codes):
        i,j = divmod(index,8)
        s,z = z%8,z//8
        digits = []
        for _ in range(6+i+j):
            digits.append(z%8)
            z //= 8
        check(z == 0)
        for r,t in product(range(4),repeat=2):
            a = digits[:5+i]+list(range(8))*r
            b = digits[5+i:]+list(range(8))*t
            c = 24+10*len(a)+25*len(b)
            w = [S[s][x]+sum(A[u][x] for u in a)
                 +sum(B[u,u,1][x] for u in b) for x in X]
            check(min(w) == c//8 and sum(w) == 2*c)
            if c%8 == 0:
                u = b[0]
                check(min(w[x]-B[u,u,1][x]+B[u,u,0][x] for x in X) < c//8)
                bad += 1
    check(bad == 128)
    print("PASS 1024 witnesses, 128 negative controls")

run()
```

```json
{
  "title": "Exact maximum frustration of mixed K5/K6 hyperbooks over a common K4",
  "tex": "\\max_\\sigma\\ell(K_4\\vee(mK_1\\sqcup nK_2),\\sigma)=\\left\\lfloor\\frac{24+10m+25n}{8}\\right\\rfloor,\\quad m\\ge5,\\ n\\ge1",
  "text": "An exact two-parameter switching extremum with constructive residue certificates and a strengthened defect inequality forcing local rigidity in integral-average cases.",
  "evidence": "Lean 4.36.0 kernel PASS. Init only. Zero axiom dependencies. 64 base certificates. Two infinite extension inductions. Three Python passes of 1024 witnesses and 128 negative controls each. Publication priority unverified.",
  "problem": "Determine the maximum frustration index over all signings of cliques glued along a common four-vertex complete spine."
}
```