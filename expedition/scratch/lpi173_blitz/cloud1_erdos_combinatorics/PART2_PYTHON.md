```python
from fractions import Fraction as F
from itertools import combinations as choose

A = [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
B = [21,37,69,25,41,73,49,81,97,22,38,70,26,42,74,50,82,98,44,76,84,56,15]
C = [23,46,92,113,139,184,197,226,13,26,52,67,104,134,161,208,
     25,35,50,70,100,140,145,200]
T = [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,
     26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
U = [85,170,51,204,15,240,67,131,37,133,25,41,73,137,145,97,161,
     193,22,38,70,134,26,74,82,146,98,194,28,44,52,148,100,164,56,88,152,104]
J = [78,432,149,360,291,216,113,390,170,325,284,195,
     393,54,338,45,228,27,7,73,56,146,448,292]

def check(p, why):
    if not p:
        raise ValueError(why)

def rows(X, b):
    return [sum(1 << j for j, x in enumerate(X) if x >> i & 1)
            for i in range(b)]

def verify(X, b, v, w, u, s=3):
    check(len(X) == v, "length")
    R = rows(X, b)
    check(all(x.bit_count() == w for x in R), "weight")
    check(len(set(R)) == b, "duplicate")
    E = [(1 << v) - 1 - x for x in R]
    for group in choose(E, s):
        z = 0
        for e in group:
            z |= e
        check(z.bit_count() >= v-u, "union")
    if s == 3:
        for i, j, k in choose(range(b), 3):
            m = (1 << i) | (1 << j) | (1 << k)
            count = sum(x & m == m for x in X)
            check(count == (R[i] & R[j] & R[k]).bit_count() <= u, "triple")
        for i in range(b):
            D = [(x % (1 << b)).bit_count() for x in X if x >> i & 1]
            check(sum(fee(d) for d in D) <= budget(b,w,u), "row")
        check(gap(b,v,w,u) <= 0, "bound")

def fee(d):
    return (max(0,d-1)*max(0,d-2)+2)//4

def budget(b,w,u):
    return ((b-1)*(b-2)*u+2*w)//4

def gap(b,v,w,u):
    return b*(5*w-budget(b,w,u))-12*v

for d in range(10001):
    check(5*d <= 12+d*fee(d), "fee")
for X,b,v,w in [(A,6,20,10),(B,7,23,10),(C,8,24,10),
                (T,6,35,15),(T,7,35,15),(U,8,38,15),(J,9,24,10)]:
    verify(X,b,v,w,1)
print("7 incidence certificates OK")

for t in range(1001):
    w, u = 10+15*t, t+1
    a, c = 23+35*t, 24+38*t
    for b,n,slack,margin in [(7,a,1,2),(8,c,0,4)]:
        v = n-1
        check(gap(b,v,w,u) == margin and gap(b,n,w,u) <= 0, "threshold")
        r = b*w-3*v
        check(0 <= r < v, "average")
        check(u*b*(b-1)*(b-2)//6 - (v+3*r) == slack, "global")
    check(2*gap(9,c,w,u) == 558+963*t+9*(t%2)-24*c, "nine")
    check((gap(9,c,w,u)>0) == (t>0), "jump")
    if t <= 12:
        verify(A+t*T+[0,0],6,a-1,w,u)
        verify(B+t*T+[0]*(c-1-a),7,c-1,w,u)
        verify(C+t*U,8,c,w,u)
print("t = 0..1000 arithmetic OK, t = 0..12 constructions OK")

def reject(tag, *args):
    try:
        verify(*args)
    except ValueError as e:
        check(str(e) == tag, "wrong rejection")
        return
    raise RuntimeError("accepted " + tag)

for b,X,i,j in [(7,B,0,17),(8,C,8,15)]:
    v = len(X)-1
    Y = [x for h,x in enumerate(X) if h not in (i,j)] + [X[i]|X[j]]
    if b == 8:
        Y[0] += 64
        Y[-1] -= 64
    verify(Y,b,v,10,2)
    verify(Y,b,v,10,1,4)
    reject("union",Y,b,v,10,1)
    Z = X[1:]
    for h in range(b):
        if not (X[0] >> h & 1):
            l = next(l for l,x in enumerate(Z) if x >> h & 1)
            Z[l] -= 1 << h
    verify(Z,b,v,9,1)
    reject("weight",Z,b,v,10,1)
    reject("length",X,b,v,10,1)
    reject("union",X,b,v+1,10,0)
print("8 negative controls rejected for the expected reasons")

def mask(I):
    return sum(1 << i for i in I)

def family(m,q):
    g = 3*m
    R = range(4*g)
    P = {mask(I) for I in choose(R,3)}
    for i in range(0,4*g,3):
        P.remove(7 << i)
    for h in range(q):
        a, c = divmod(h,g)
        for x in range(g):
            I = [x,g+(x+a)%g,2*g+(x+c)%g,3*g+(x-a+c)%g]
            for L in choose(I,3):
                P.remove(mask(L))
            P.add(mask(I))
    return sorted(P)

for m in range(1,101):
    b = 12*m
    for q in sorted({0,1,9*m*m//2,9*m*m}):
        w = (b-1)*(b-2)//2-2*q-1
        n = m*(4*w-q)
        check(gap(b,n,w,1) == 0 < gap(b+1,n,w,1), "equality")
        old = F(3*b*w-b*(b-1)*(b-2)//6,8)
        check(n-old == F(b,24), "saving")
        if m <= 2:
            verify(family(m,q),b,n,w,1)
print("8 transversal constructions OK, exact improvement b/24 OK")
```

```json
{
  "title": "Exact thresholds for three-edge hypergraph configurations",
  "tex": "w=10+15t,\\quad u=1+t,\\quad V_7(t)=23+35t,\\quad V_8(t)=24+38t\\qquad(t\\geq0).",
  "text": "For distinct w-element sets with triple intersections of size at most u, local integer rounding and explicit incidence constructions determine the minimum ground-set sizes for seven and eight blocks. Complementation establishes two infinite exact threshold families. A further transversal construction improves the unrounded generalised second Johnson lower bound by b/24.",
  "evidence": "Exact arithmetic verification passed under all three requested Python configurations, with eight negative controls rejected. The general inequality and both threshold families passed Pure-Init Lean 4.28.0-pre WebAssembly elaboration. Native Lean 4.36.0 verification and independent priority confirmation remain outstanding.",
  "problem": "Erdős #1157 — exact parameter families of the Brown–Erdős–Sós extremal problem. The unrestricted problem remains open."
}
```