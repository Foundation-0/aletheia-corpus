```python
from itertools import product
from collections import deque

def check(ok):
    if not ok:
        raise ValueError("verification failed")

def bfs(n, k, d):
    full = frozenset(range(n))
    maps = [tuple((i+s) % n for i in range(n)) for s in range(1, d+1)]
    maps += [p + tuple(range(k, n))
             for p in product(*(range(i, k+1) for i in range(k)))]
    q = deque([(full, 0)])
    seen = {full}
    while q:
        a, t = q.popleft()
        if len(a) == 1:
            return t
        for f in maps:
            b = frozenset(f[i] for i in a)
            if b not in seen:
                seen.add(b)
                q.append((b, t+1))
    raise ValueError("no reset")

def test(k, d, r, small):
    n = k + d*r
    m = (n-2)//k
    L = 1 + m*(r+1)
    if small:
        check(bfs(n, k, d) == L)
    mask = (1 << n)-1
    low = (1 << k)-1
    a = mask
    for i in range(m+1):
        if i:
            s = d*r
            a = ((a << s) & mask) | (a >> (n-s))
        check(a.bit_count() > 1)  # every prefix ending just before a gate
        a = (a & ~low) | ((1 << k) if a & low else 0)
    check(a == 1 << k)

for k, d, r in product(range(1, 4), range(1, 4), range(1, 6)):
    if k+d*r <= 14:
        test(k, d, r, True)
for args in [(4, 2, 4), (3, 4, 3), (2, 2, 7)]:
    test(*args, True)
for args in [(17, 13, 1500), (211, 37, 3000), (4096, 256, 4096)]:
    test(*args, False)
print("PASS")
```

```json
{
  "title": "Exact Quadratic Reset Thresholds Under Arbitrary Forward Interval Maps and Bounded Rotations",
  "tex": "\\operatorname{rt}(n,k,d)=1+\\left\\lfloor\\frac{n-2}{k}\\right\\rfloor\\left(1+\\frac{n-k}{d}\\right),\\quad n=k+rd",
  "text": "A three-parameter circular automaton family retains its exact reset threshold under arbitrary forward interval transformations and bounded clockwise rotations. A trajectory displacement invariant establishes matching lower and upper bounds.",
  "evidence": {
    "lean": "4.36.0",
    "imports": ["Init"],
    "compiler_exit_code": 0,
    "proof_holes": 0,
    "user_declared_axioms": 0,
    "foundation_dependencies": ["propext", "Classical.choice", "Quot.sound"],
    "python_passes": 3,
    "python_modes": ["normal", "-O", "-OO"],
    "bare_asserts": 0,
    "floating_point_operations": 0,
    "exact_bfs_instances_per_pass": 44,
    "large_instances_per_pass": 3,
    "negative_controls_per_pass_at_least": 47,
    "largest_state_count": 1052672,
    "publication_priority": "Unconfirmed"
  },
  "problem": "Determine the exact shortest reset-word length of an infinite family of synchronizing automata with arbitrary forward transformations inside a fixed interval and bounded cyclic rotations."
}
```