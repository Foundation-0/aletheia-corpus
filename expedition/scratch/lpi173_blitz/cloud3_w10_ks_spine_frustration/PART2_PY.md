## Exact maximum frustration of \(K_{2,3,m}\)

**Theorem.** Let \(F(m)\) denote the maximum frustration index over all signings of the complete tripartite graph \(K_{2,3,m}=K_{2,3}\vee mK_1\). For every integer \(m\ge0\),

\[
\boxed{
F(m)=3+\left\lfloor\frac{25m}{16}\right\rfloor
-\mathbf1_{m\bmod16\in\{0,2,9,13\}}
-\mathbf1_{m\in\{0,1,6\}}.
}
\]

- **Persistent losses:** residues \(0,2,9,13\pmod{16}\).
- **Additional exceptions:** precisely \(m=0,1,6\).
- **Sharp eventual periodicity:** \(F(m+16)=F(m)+25\) for every \(m\ge7\).

**Proof summary.** Normalize page signatures into 16 types. Four-switch averaging and paired-switch congruences establish the upper bound. At \(m=6\), hypothetical frustration 12 forces a collection of four switching costs to sum to at most 46, contradicting the required 48. Explicit extremal signings for \(0\le m\le22\), extended by blocks containing every normalized page type exactly once, establish equality universally.

**Novelty status.** Independently derived and formally verified in Pure-Init Lean 4.36.0. No matching formula was found in the literature examined. The result appears novel, although publication priority remains unconfirmed.

## Independent exact Python verification

The script exhaustively searches signing multiplicities using integer arithmetic and necessary marginal inequalities, independently of the Lean construction table. All 55 tested optima agreed with the theorem.

```python
from itertools import product
I,J = range(4),range(16)
def d(x):
    k = x.bit_count()
    return min(k,5-k)
M = [[d(x^p) for p in J] for x in J]
def possible(m,t):
    for r in (0,1):
        h = [sum(((x>>2)^z^(7*((x>>i)&1))).bit_count()
                 for i,z in enumerate((0,r))) for x in J]
        for p in product(range(m+1),repeat=3):
            if sum(p)>m: continue
            n = p+(m-sum(p),)
            base = [h[x]+sum(n[j]*M[x][4*j] for j in I) for x in J]
            if min(sum(base[x:x+4]) for x in range(0,16,4))<4*t: continue
            def marginal(k):
                pairs = [(x,x^k) for x in J if not x&k]
                other = 3^k
                D = [[M[x][4*j+other]+M[y][4*j+other]-M[x][4*j]-M[y][4*j]
                      for j in I] for x,y in pairs]
                for a in product(*(range(i+1) for i in n)):
                    if all(base[x]+base[y]+sum(q*v for q,v in zip(a,row))>=2*t
                           for (x,y),row in zip(pairs,D)):
                        yield a
            for a,b in product(marginal(2),marginal(1)):
                choices = [range(max(0,u+v-i),min(u,v)+1) for i,u,v in zip(n,a,b)]
                for c in product(*choices):
                    counts = [q for i,u,v,w in zip(n,a,b,c) for q in (i-u-v+w,u-w,v-w,w)]
                    if all(h[x]+sum(p*q for p,q in zip(M[x],counts))>=t for x in J):
                        return True
    return False
for m in range(55):
    top = 3+m*sum(M[0])//16
    t = next(k for k in range(top,-1,-1) if possible(m,k))
    f = (48+25*m)//16-(m%16 in (0,2,9,13))-(m in (0,1,6))
    if t!=f: raise ValueError((m,t,f))
    print(m,t,flush=True)
```