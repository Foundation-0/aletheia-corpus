# ASTRA referee report on universal Bochner–Forman curvature

All Betti numbers refer to the flag complex of a finite simple graph. Pairs use $(\mathbb Q,\mathbb F_2)$ in that order.
Grades are provisional. N0 denotes classical material, N1 a direct specialization or example, N2 a candidate new structural result. No priority claim is implied.

| Claim in [NEON](../NEON_UNIVERSAL_FORMAN_BOCHNER.md) | Verdict | Novelty |
|---|---|---|
| 1. Connected regular rigidity at $F_1\ge0$ | `SURVIVED_SHIP_MATH0` | N2 |
| 2. Regular mod-3 law at $F_1\ge-1$ | `SURVIVED_SHIP_MATH0` | N1 |
| 3. Period-three construction in every $d=3t+1$, $t\ge1$ | `SURVIVED_SHIP_MATH0` | N2 |
| 3. Three families suffice without vertex transitivity | `FALSIFIED_COUNTEREXAMPLE` | N2 |
| 3. Vertex-transitive (VT) three-family classification | `SURVIVED_REFINED` | N2, partial |
| 4. Exact $\Delta_k$ margin and strict positivity criterion | `SURVIVED_SHIP_MATH0` | N0 |
| 4. Flag $\mathbb{RP}^2$ coefficient separation | `SURVIVED_REFINED` | N1 |
| 4. Every closed flag pseudomanifold blowup has $\min F_k=0$ | `FALSIFIED_COUNTEREXAMPLE` | N1 |

## 1–2. Equality and the residue classes

For an oriented edge $uv$ put $W=N(u)\cap N(v)$, $X=N(u)\setminus N[v]$, $Y=N(v)\setminus N[u]$.
The diagonal is $2+|W|$. Opposite incidence products cancel on triangles, leaving radius $|X|+|Y|=2(d-1-|W|)$.
Normalize a nonzero harmonic cochain to maximum absolute value $\alpha(u,v)=1$. The row equation sums $\alpha(x,u),\alpha(v,y)$ over $X,Y$ to $2+|W|$.
If $F_1\ge0$, equality forces all summands to be 1, $d=3t-1$, $|W|=2t-2$, $|X|=|Y|=t$.
For $w\in W$, triangle closure gives $\alpha(u,w)+\alpha(w,v)=1$. Contact with $X$ forces the first term zero, contact with $Y$ the second.
Each $x\in X$ has $2t-2$ common neighbors with $u$, at most $t-1$ in $X$. The two disjoint contact sets in $W$ thus have exactly $t-1$ vertices each.
Equality makes $X,Y$ cliques completely joined to their respective contact sets. Each $X$-contact $w$ maximizes $wv$, so $N(v)\setminus N[w]=Y$ by size.
Hence $w$ and $u$ have identical closed neighborhoods, and likewise on the other side. These classes have size exactly $t$ since the opposite side misses $X$ or $Y$.
Apply this same local result to every maximizing $xu,vy$. Each outer clique is a single class since the class is contained in the corresponding private set of size $t$.
Iteration gives a connected 2-regular quotient by closed neighborhoods. Classes coincide or are disjoint, excluding partial closure. A triangle would merge all classes.
Thus $G=C_\ell[K_t]$, $\ell\ge4$. Conversely the cross edges have margin 0 and internal edges $3t$. Collapsing twins gives the cycle and $\beta_1=(1,1)$.
Since $F_1=4-2d+3|W|\equiv1+d\pmod3$, the floor $-1$ improves to $+1$ for $d\equiv0$ (rational vanishing) and 0 for $d\equiv2$ (Theorem 1).

## 3. The exceptional residue

For $C_{3k}[(K_t,K_{t+1},K_{t+1})^k]$, $k\ge2$, three consecutive sizes sum to $3t+2$. Twin collapse gives $\beta_1=(1,1)$.
Margins $-1,2,3t+2$ occur on $2kt(t+1),k(t+1)^2,kt(3t+1)/2$ edges respectively. Negative incidences per vertex are $2t+2$ or $t$, excluding VT.
Unequal twin sizes exclude uniform lifts. Squares $C_\ell^2$ ($\ell\ge7$) and lines of triangle-free cubic graphs are twin-free.
All 12 pairs $(k,t)\in\{2,3,5\}\times\{1,2,3,4\}$ passed. At $k=2$ triangle counts were 12, 76, 234, 528.
The hybrid and prism line graph gave $(V,E,T)=(8,16,7),(9,18,8)$ respectively, both with minimum $-1$ and $\beta_1=(2,2)$.

**VT reduction.** Assume $d=3t+1$, $t\ge1$, positive rational $\beta_1$ and floor $-1$. A maximizing edge has margin $-1$, so $|W|=2t-1$, $|X|=|Y|=t+1$.
The deficits $1-\alpha(x,u),1-\alpha(v,y)$ are nonnegative and sum to 1. If $w$ touches both $x,y$, their deficits dominate $\alpha(u,w),\alpha(w,v)$ respectively by closure.
Thus those two deficits consume the entire budget. Delete that pair if such a contact exists. The remaining sides have disjoint contacts in $W$ since another shared contact would require another unit.
One side sees at most $t-1$ members of $W$. In its endpoint's open link it misses at least $t$ members plus the opposite endpoint, giving a missing $K_{t,t+1}$.
Missing degrees are at most $t+1$ by the floor and at least 1 by VT. Indeed uniform true-twin multiplicity divides both $d+1$ and $|X|$, hence is 1.
At $d=7$ all 46 labeled completions with marked missing $K_{2,3}$ and missing degrees 1–3 failed. Four realizable links passed.
The verifier prunes directed edge identifications of common neighbors lacking compatible labels at a triangle's third vertex. Actual identical links retain their charts inductively.
At $d=4$ links are $2K_2,P_4,C_4$. The last violates the maximum-edge count. For $2K_2$ each edge lies in one triangle and each vertex in two.
Taking triangles as vertices and their intersections as edges gives a simple cubic triangle-free root (a root triangle would reuse an edge in two triangles).
For $P_4$ mark edges in two triangles. Marked degree is two and each triangle has at least two marks by the link. There are $n$ triangles and $2n$ mark incidences, so each has exactly two.
Hence every unmarked edge closes a marked two-step path and every such path closes by the link. Connectivity gives a cycle square of length at least 7.
No VT exception found. The general $d=3t+1\ge10$ exclusion remains open in this audit.

## 4. Higher dimensions and the failed minimum

For $\tau_i=\sigma\setminus\{v_i\}$ let $t(\tau_i),q(\sigma)$ count common neighbors of the respective simplices. The diagonal is $k+1+q$.
Each ridge contributes $t(\tau_i)-1-q$ surviving unit entries. Shared cofaces cancel by $\partial^2=0$, and smaller intersections contribute nothing.
Thus $F_k=2(k+1)-\sum_i t(\tau_i)+(k+2)q$. Strict positivity everywhere forces rational vanishing by diagonal dominance and Hodge theory.
This specializes [Forman (2003), Def. 0.3 and §2](https://link.springer.com/content/pdf/10.1007/s00454-002-0743-x.pdf) and [classical discrete Hodge theory](https://arxiv.org/pdf/1105.2712).
Five cross-polytopes ($r=2,\ldots,6$) passed $F_k=2(r-k-1)$ through top degree. Five surfaces were tested at multiplicities 1 and 2.
Doubled octahedron, icosahedron and $T_{4,4}$ gave $F_2$ sets $\{0,6\},\{0,4\},\{0,2\}$ respectively. The torus retained rational ranks $(2,1)$ in degrees 1,2.
The flag projective plane has counts $(21,60,40,0)$, $F_2\equiv0$, $\beta_1=\beta_2=(0,1)$ and $B_2$ Smith factors $1^{39},2$.
The torsion is in integral $H_1$. Nonnegativity alone need not kill rational homology, as the sphere shows. [Smaller flag examples are known](https://arxiv.org/pdf/1909.03303).
Cross-fibre facets always have margin zero, but on a surface a triangle doubling vertex $p$ has $F_2=a(7-\deg p)$ in the $K_a$ lift by substitution.
In $(\operatorname{susp} C_8)[K_2]$ both copies of a pole plus one equatorial vertex give $-2$. Counts are $(20,106,224,216)$ with 32 negative, 128 zero and 64 positive ($+6$) triangles.
The doubled lift of the double suspension also has $\min F_3=-2$ among 1,324 tetrahedra and $\beta_3=(1,1)$.

## Exact replay and R4

Existing $n\le10$ regression including repetitions and the singleton gave 6,779 connected regular outputs, 137 nonnegative and 184 at floor $-1$ or better.
Of those 184, 60 had positive rational $\beta_1$ (13 uniform cycles, 12 squares, 1 line, 34 others). This count includes non-VT graphs.
Also checked 12 uniform lifts and irregular and disconnected controls. Signed integer Gram rows, fraction-free rational ranks and binary elimination agreed with the stated checks.
Python 3.14.8 AST checks found 0 floats, 0 true divisions and 0 bare asserts. Each of `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` ran the verifier with RC=0 and 0 stderr bytes.
Both `cmp` comparisons passed. Each stdout had 49 lines, 3,557 bytes, SHA-256 `4dce856540a5d4166ab5c31bc4101a3d56502f8c470340dee6a546b512083dc6`.
`sha256sum verify_bochner_forman_guillotine.py` gave `69466108e3abc241ca44bd63e75773e36c20fb8a7f4f77a485d2a94333647042`.
