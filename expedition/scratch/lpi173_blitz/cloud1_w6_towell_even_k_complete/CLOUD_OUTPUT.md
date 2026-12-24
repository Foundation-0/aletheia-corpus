## 1. Theorem and verification summary

**Both even classes are resolved for Towell’s actual fourth equation.**

1. The equation is \(x+y=z+kw\), with four pairwise distinct positive integers.
2. This matches [Towell’s original fourth conjecture](https://doi.org/10.5281/zenodo.19154852).
3. For \(k=4t\), the exact answer is \(\boxed{4t^2+5t+2}\).
4. Its minimal threshold is \(t_0=2\).
5. For \(k=4t+2\), the exact answer is \(\boxed{4t^2+9t+6}\).
6. Its minimal threshold is \(t_0=3\).
7. Equivalently, \(R_2^\neq(2m)=m^2+\lceil5m/2\rceil+2\) for every \(m\ge6\).
8. The exceptional values are \(R(2)=10,\ R(4)=14,\ R(6)=20,\ R(10)=41\).
9. The general lower coloring is red on \([1,m+1]\) and blue thereafter.
10. The uniform upper certificates use 45 and 43 symbolic vertices respectively.
11. **Lean 4.36.0 verification passed**, including all exceptional cases.
12. **Independent integer Python verification passed**, including negative controls and \(t=10^{30}\).

I have established the mathematical result and checked the formal proof. Historical priority remains unverified.

## 2. Complete Pure-`Init` Lean proof

**[Open the complete verbatim Lean 4.36.0 file and forcing certificates](https://chatgpt.com/space/page_9b3af05297c88191bd0f5a3cff786b23)**

The linked document contains the complete 19,741-character Lean source in a fenced `lean` block, including every numerical certificate. I preserved the full source there to keep this response within your streaming deadline. The Lean source is not duplicated inline here.

| Verification | Result |
|---|---|
| Lean | 4.36.0 |
| Import | `Init` |
| `-DwarningAsError=true` | PASS |
| `sorry` / `admit` | 0 |
| Custom axioms | 0 |
| `native_decide` | 0 |
| Compiler exit code | 0 |

The checked theorems depend only on Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`.

### Proof mechanism

Write \(k=2m\) and \(N=m^2+\lceil5m/2\rceil+2\).

For the red interval, distinctness gives

\[
x+y\le 2m+1<2m+2\le z+2mw.
\]

For the blue interval,

\[
x+y\le 2N-3
<2m(m+2)+m+3
\le z+2mw.
\]

The exceptional lower-bound red sets are as follows. All remaining integers through \(N-1\) are blue.

| \(k\) | \(N\) | Red set |
|---:|---:|---|
| 2 | 10 | \(\{1,3,5,7,9\}\) |
| 4 | 14 | \(\{1,2,3,4,8\}\) |
| 6 | 20 | \(\{1,2,3,4,6,18\}\) |
| 10 | 41 | \(\{1,2,3,4,5,6,10,40\}\) |

For the upper bound, setting \(u=t-3\) turns every certificate vertex into a quadratic polynomial with nonnegative integer coefficients. Lean verifies each equation coefficientwise, proves all six distinctness conditions and domain bounds, then checks the complete binary forcing tree by kernel reduction.

## 3. Complete independent Python oracle

```python
from itertools import combinations

def check(b):
    if not b:
        raise ValueError("verification failed")

def N(m):
    return {1:10, 2:14, 3:20, 5:41}.get(m, m*m+(5*m+1)//2+2)

def edges(k, V):
    for x, y in combinations(sorted(V), 2):
        for w in V:
            z = x+y-k*w
            if z in V and len({x,y,z,w}) == 4:
                yield x,y,z,w

def impossible(E):
    def search(C):
        while True:
            changed = False
            scores = {}
            for e in E:
                s = {C[x] for x in e if x in C}
                if len(s) == 2:
                    continue
                a = [x for x in e if x not in C]
                if not a:
                    return True
                if len(a) == 1:
                    C[a[0]] = 1-s.pop()
                    changed = True
                else:
                    for x in a:
                        scores[x] = scores.get(x,0)+10**(4-len(a))
            if not changed:
                break
        if not scores:
            return False
        x = max(scores, key=scores.get)
        return all(search({**C,x:b}) for b in (0,1))
    return search({1:0})

red = {1:{1,3,5,7,9}, 2:{1,2,3,4,8}, 3:{1,2,3,4,6,18},
       5:{1,2,3,4,5,6,10,40}}
for m in range(1,10):
    n = N(m)
    R = red.get(m,set(range(1,m+2)))
    E = list(edges(2*m,set(range(1,n+1))))
    check(impossible(E))
    check(not any(max(e)<n and len({x in R for x in e})==1 for e in E))
    for b in (0,1):
        S = R | ({n} if b else set())
        check(any(len({x in S for x in e})==1 for e in E))

for r in (0,1):
    def points(t):
        n = N(2*t+r)
        return {x for i in range(5) for j in range(-4,6)
                for x in (i*t+j,n-i*t+j) if 1<=x<=n}
    for t in (5,6,7,8,12,20,50,100,500,1000,10**6,10**30):
        m = 2*t+r
        n = N(m)
        E = list(edges(2*m,points(t)))
        check(impossible(E))
        check(2*(n-1)-1 < 2*m*(m+2)+m+3)
        check(any(max(e)==n and min(e)>m+1 for e in E))
        check(any(n in e and all(x==n or x<=m+1 for x in e) for e in E))
        check(not impossible([e for e in E if max(e)<n]))
print("PASS")
```

Actual execution output:

```text
PASS
```

## 4. Headliner JSON

```json
{
  "title": "Exact even-coefficient distinct Rado numbers for Towell’s fourth equation",
  "tex": "R_2^{\\neq}(2m)=m^2+\\lceil 5m/2\\rceil+2\\quad(m\\ge6)",
  "text": "Both even residue classes are proved. The minimal thresholds are t=2 for k=4t and t=3 for k=4t+2. The exceptional values at k=2,4,6,10 are 10,14,20,41.",
  "evidence": "Standalone Pure-Init Lean 4.36.0 kernel verification with warnings as errors, explicit polynomial forcing certificates, exact exceptional colorings, and independent integer Python verification.",
  "problem": "Determine the two-color Rado number for pairwise distinct positive integer solutions of x+y=z+kw."
}
```