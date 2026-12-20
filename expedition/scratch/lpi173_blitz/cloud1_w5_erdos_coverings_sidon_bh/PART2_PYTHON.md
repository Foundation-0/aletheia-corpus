```python
def need(ok):
    if not ok:
        raise ValueError("verification failed")

def colorable(edges, c):
    while True:
        size, branch = len(c), None
        for e in edges:
            seen = {c[x] for x in e if x in c}
            if len(seen) == 2:
                continue
            free = [x for x in e if x not in c]
            if not free:
                return False
            if len(free) == 1:
                c[free[0]] = 1 - seen.pop()
            elif branch is None:
                branch = free[0]
        if len(c) == size:
            return branch is None or any(
                colorable(edges, {**c, branch: i}) for i in (0, 1))

def check(k, s):
    p = (k+1)*s+1
    m = (k+1)*p+1
    n = (k*k+3*k+1)*s+k+2
    q = p+1-k
    def blue(x):
        return p <= x < m
    def avoids(t):
        for y in range(s, (t-s)//k+1):
            for x in range(s, t-k*y+1):
                if x != y and blue(x) == blue(y) == blue(x+k*y):
                    return False
        return True
    need(avoids(n-1))
    need(not avoids(n))
    v = {s, s+1, s+2, 2*s, p, p+1, q, p+k*s, p+1+k*s,
         p+k*q, p+k*q+k*s, m, n}
    for b in {s+1, 2*s, min(s+2, 2*s)}:
        d = s+1 if b != s+1 else max(s+2, 4)
        v.add(s+b)
        for x in (d, d+k*s, d+k*b):
            v.update((x, x+k*s, x+k*b, x+k*(s+b)))
    need(min(v) == s and max(v) == n)
    edges = [(x,y,x+k*y) for y in sorted(v) for x in sorted(v)
             if x != y and x+k*y in v]
    need(not colorable(edges, {s: 0}))
    need(colorable([e for e in edges if e[2] < n], {s: 0}))

for k in range(2, 16):
    for s in range(1, 6):
        check(k, s)
print("PASS: 70 cases, 140 negative controls")
```

```json
{
  "title": "Exact shifted distinct weighted Schur thresholds",
  "tex": "D_k(s)=(k^2+3k+1)s+k+2\\quad(k\\ge2,\\ s\\ge1)",
  "text": "Every two-coloring of [s,N] forces pairwise distinct monochromatic x+ky=z exactly at the stated endpoint. For s=1 the threshold is (k+1)(k+3).",
  "evidence": "Lean 4.36.0 Init-only kernel verification passed. Explicit avoiding coloring and parametric forcing proof. Three Python runs passed with 70 cases and 140 negative controls each. Priority unconfirmed.",
  "problem": "Target A: exact two-color distinct-variable weighted Schur numbers on arbitrary positive integer intervals."
}
```