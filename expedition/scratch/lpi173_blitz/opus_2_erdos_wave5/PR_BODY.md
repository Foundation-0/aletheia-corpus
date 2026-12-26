## Erdős Problem 635: exact maximum for $N \le 5t$

Adds `studies/erdos-635-window/`.

Fix $t\ge1$. A set $A\subseteq\{1,\dots,N\}$ is admissible if no $a<b$ in $A$ has $b-a\ge t$ and $(b-a)\mid b$. Let $M(t,N)$ be the largest size of an admissible set. Part (i) of the problem, "how large can $|A|$ be?", is open in formal-conjectures (`erdos_635.parts.i`).

Put $F(t,N)=N$ for $N\le2t-1$, and for $N\ge2t$
$$F(t,N)=\lceil N/2\rceil+t-1+\max\bigl(0,\lfloor N/8\rfloor-\lfloor (t-1)/2\rfloor\bigr).$$

The study proves, for every $t\ge1$:

1. **Exact window.** $M(t,N)=F(t,N)$ for all $N<5t$.
2. **Boundary.** $M(t,5t)=F(t,5t)$ if $8\nmid t$, and $M(t,5t)=F(t,5t)-1$ if $8\mid t$. So $N<5t$ is the largest window $N<ct$ on which $F$ is exact for every $t$. The smallest failure is $M(8,40)=28<29=F(8,40)$.
3. **Upper bound.** $M(t,N)\le F(t,N)$ for all $N<6t$.

The extremal sets are $\{1,\dots,2t-1\}\cup\{\text{odd}\}\cup\{n\equiv0\ (8),\ n\ge4t\}$, with the point $5t$ removed when $8\mid t$. The upper bound comes from an explicit matching of conflicting pairs, $(j,2j)$ and $(3d,4d)$. At $N=5t$ with $8\mid t$ it gains one more pair, $(4t,5t)$.

### Scope

$M(t,N)$ for $N>5t$ is not determined, so part (i) remains open beyond this range. On $(5t,6t)$ the maximum also falls below $F$ at other points, for example $M(6,32)=22$. The case $t=1$ is Erdős's observation and is already proved in formal-conjectures. The README records how the definitions correspond to `Erdos635.IsAdmissible` and `maxCard`. That translation is not formalised, because the development uses core Lean only. No claim of priority is made.

### Verification

- **Lean 4.36.0**, core library only, `warningAsError = true`. There is no `sorry`, `admit`, `native_decide` or custom axiom. `CheckAxioms.lean` checks all 41 stated theorems (180 declarations including auxiliary ones). Every axiom list is a subset of `[propext, Classical.choice, Quot.sound]`. All four modules pass `leanchecker -v` and `leanchecker --fresh`.
- **`verify.py`** is independent of the Lean code and uses integer arithmetic only. It runs 9,157 checks: exact maxima by branch and bound, cross-checked by exhaustive enumeration for small $N$; $M=F$ on all 4,060 pairs with $t\le40$, $N<5t$; the boundary law for $t\le40$; $M\le F$ on $5t<N<6t$; the constructions; and negative controls. The controls cover rejected conflicting pairs, the undropped set failing when $8\mid t$, no admissible set of size $M+1$, and a 12-pair matching certifying $M(8,40)\le28$. Output is byte-identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.
- To reproduce: `sh studies/erdos-635-window/replay.sh` (add `--fresh` for `leanchecker --fresh`).
