# ASTRA · Rigidity Trophy 2 · Phase 2 referee report

| Claim from the [probe](../NEON_RIGIDITY_TROPHY2_PROBE.md) | Verdict | Failures on the saved two-prime run |
|---|---|---|
| $K_{n_1,\ldots,n_k}-e$, $(s,\rho)$ under the #632 triangle rank convention | `SURVIVED_SHIP_MATH0` | 0/51,213 |
| Single-edge generic global rigidity criterion | `SURVIVED_SHIP_MATH0` | 0/51,213 |
| A-II with the raw triangle score even off its rank branch | `FALSIFIED_COUNTEREXAMPLE` | 69/51,213 |
| Unrestricted $-M_{\binom b2}$ | `FALSIFIED_COUNTEREXAMPLE` | 239/444 |
| Non-pure matchings, even with independent cuts | `FALSIFIED_COUNTEREXAMPLE` | 239/239 |
| Pure tripartite matchings | `SURVIVED_REFINED` | 0/205 |
| Bent cuts without purity | `FALSIFIED_COUNTEREXAMPLE` | 16/27 overall, 16/16 non-pure |
| Pure bent cuts | `SURVIVED_REFINED` | 0/11 |
| Arbitrary sets of the right size on pure graphs | `FALSIFIED_COUNTEREXAMPLE` | Fans 11/11, grids 5/11 |
| Odd-rank Hendrickson counterexamples, positive factors and odd $c$ | `SURVIVED_SHIP_MATH0` | 0/60 odd, 0/88 including even ranks |
| B for every solution of the displayed equations alone | `FALSIFIED_COUNTEREXAMPLE` | 1/1 negative-factor control |

**Phase 2 · Lean 4.37.1.** The single-edge and odd-rank laws passed 100% of tests in their intended domains. Advance both to proof development with the triangle convention and positive-factor hypothesis explicit. The finite-field tests leave the generic real proofs open.

## A · Single-edge deletion

Sort $n_1\ge\cdots\ge n_k$, take $d\ge1$, $k\ge2$, $N=\sum n_i$, $m=N-d-1\ge1$, $b=m-n_1$, and delete between parts $i<j$. Write $s_0,\rho_0$ for the parent stress dimension and maximum stress rank.
Use [#632, Theorem 1](../../global_rigidity_multipartite/MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md). For $n_1\le m$, `base()` uses general, star and raw triangle scores $(g,a,t)=(-\mu,\sigma-\mu,\theta-\mu)$, omitting $t$ for $k=2$.

1. If $s_0=0$ return $(0,0)$. If $n_i=m$, remove the degree-$d$ endpoint in part $i$ and recompute on the smaller complete multipartite graph.
2. For $b=1$, $i>1$, $n_j\ge3$, keep $(s_0,\rho_0)$ when $s_0=a$ (coloop). Otherwise the remaining rules apply.
3. Return $(0,0)$ for $s_0=1$. Else return $(s_0-1,\rho_0)$ except that the following two cases give $\rho=2$.
   - **I** requires $b=1$, $i>1$, $n_j\ge3$, $g=a+1$ and $a\ge1$. All remaining edges between leaves of size at least three become coloops.
   - **II** requires $b=2$, $i>1$, $n_i+n_j=m-1$, $s_0=a$, **$n_2+n_3<m$ or $a>t$**, and $2-\sum_{h\notin\{1,i,j\}}\binom{n_h}{2}=s_0-1\ge1$. All $n_i n_j-1$ remaining block edges become coloops.
4. The child is generically globally rigid iff $\rho_0=m$, $s_0\ge2$, $n_i<m$ and I does not occur.

The run covered $k=2,\ldots,5$ and $d=1,\ldots,15$ (51,211 cases), plus two at $d=16$. Largest, smallest and equal-size pairs contributed 12,706, 12,935 and 9,775 overlapping tests. Cases I and II occurred 162 and 69 times respectively.

**Smallest raw-score miss.** At $d=10$, $K_{12,7,6}-e_{7,6}$ has $m=14$, $g=a=t=3$, $7+6<14$. Requiring $a>t$ predicts $(2,4)$. Both fields gave $(3,4)\to(2,2)$ with 41 block coloops.

**Proof obligation.** Merging the incident parts gives the stresses vanishing on their entire block. For $n_i<m$ and $s_0>1$, prove that one edge cut preserves maximum rank when this subspace has codimension at least two (23,516 checks), and classify codimension one by the merged scores.

## A · Matching and other cuts

For $b\ge1$ and leaf sizes $x=n_2,y=n_3\ge b+2$, set $c=m-x-y\ge1$ and $q=\binom b2$. The proposal predicts $\rho_0=2b$ and child $(s,\rho,z)=(bc,2\min(b,c),xy-q)$, where $z$ counts surviving leaf-block edges zero in every stress. This predicts a rank drop only for $c<b$.
**Pure** means $k=3$ and $s_0=bc+q$. **Independent** means $s_0-s=q$. Offsets start at zero. For $0\le h<q$, matching edges are $(h,h)$, bent replaces $(1,1)$ by $(0,1)$, fan uses $(0,h)$ and grid uses $(\lfloor h/(b-1)\rfloor,h\bmod(b-1))$.

| Suite | Any failure | Wrong $s$ | Wrong $\rho$ | Wrong $z$ | Wrong $\rho$ or $z$ | Pure failures | Failures among independent cuts |
|---|---:|---:|---:|---:|---:|---:|---:|
| `M_b1`, $q=0$ | 12/84 | 12 | 12 | 12 | 12 | 0/72 | 12/84 |
| `M_b2`, $q=1$ | 48/109 | 48 | 33 | 47 | 47 | 0/61 | 48/109 |
| `M_b3`, $q=3$ | 73/124 | 73 | 60 | 69 | 70 | 0/51 | 73/124 |
| `M_b4`, $q=6$ | 106/127 | 106 | 93 | 104 | 104 | 0/21 | 106/127 |
| `bent` | 16/27 | 16 | 11 | 10 | 11 | 0/11 | 16/27 |
| `fan` | 27/27 | 24 | 25 | 27 | 27 | 11/11 | 10/10 |
| `grid` | 21/27 | 19 | 17 | 17 | 18 | 5/11 | 14/20 |

### Smallest witnesses by vertex count within each tested failure mode

| Failure mode | $d$ | Parent and cut | Predicted $(s,\rho,z)$ | Observed $(s,\rho,z)$ |
|---|---:|---|---|---|
| Extra stresses, $b=1$ | 4 | $K_{6,3,3}-M_0$ | $(1,2,9)$ | $(7,7,0)$ |
| Extra stresses, $b=2$ | 5 | $K_{7,4,4}-M_1$ | $(2,2,15)$ | $(11,9,0)$ |
| Extra stresses, $b=3$ | 6 | $K_{8,5,5}-M_3$ or bent, fan, grid | $(3,2,22)$ | $(15,11,0)$ |
| Extra stresses, $b=4$ | 7 | $K_{9,6,6}-M_6$ or bent | $(4,2,30)$ | $(19,13,0)$ |
| Center vanishes, short leaf | 9 | $K_{11,8,4}-M_1$ | $(2,2,31)$ | $(3,4,0)$ |
| Center vanishes, rank agrees but support fails | 9 | $K_{12,8,4}-M_1$ | $(4,4,31)$ | $(5,4,0)$ |
| Center vanishes, $b=3$ | 10 | $K_{12,9,5}-M_3$ | $(3,2,42)$ | $(5,6,0)$ |
| Strict star over general score, $b=3$ | 11 | $K_{13,10,5}-M_3$ or bent | $(3,2,47)$ | $(5,6,0)$ |
| Center vanishes, $b=4$ | 12 | $K_{14,11,6}-M_6$ or bent | $(4,2,60)$ | $(7,8,0)$ |
| Fourth part reduces dimension | 12 | $K_{12,7,6,2}-M_1$ | $(2,2,41)$ | $(1,2,41)$ |
| Fourth part kills all stresses | 15 | $K_{14,8,8,3}-M_3$ | $(3,2,61)$ | $(0,0,61)$ |
| Pure fan, only two independent cuts | 12 | $K_{14,8,8}$, fan of 3 | $(3,2,61)$ | $(4,6,5)$ |
| Pure grid, only five independent cuts | 14 | $K_{16,10,9}$, $2\times3$ grid | $(4,2,84)$ | $(5,6,12)$ |

The first four attain the lower bound $N\ge3b+9$ from the size hypotheses. For $K_{8,5,5}-M_3$, $102$ edges and rigidity rank at most $6\cdot18-21=87$ force $s\ge15$ over the reals. The parent has $s_0=18$ versus star score 10. In total 233/444 matchings failed on rank or support alone. The $b=2$ matching prediction omits the conditions of A-II.

By [#632, §2, (6)](../../global_rigidity_multipartite/MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md), a tight star forces each stress form to vanish on $L\times L$ for the center span $L$. In $K_{12,9,5}$, $s_0=a=8>bc+q=6$. The size-five leaf contributes $\binom{5-3+1}{2}-5=-2$ before truncation, so the star omits it. Three independent cuts still leave five stresses.

**Refined lemma.** For three parts, the subspace vanishing separately on all three Gale spans has dimension $bc+q$. Purity makes it the full space. Any $q$ independent block evaluations then leave exactly the proposed subspace, including for pure matchings and bent cuts when the edges fit.
Both leaf spans $X,Y$ project onto the $b$-dimensional Gale quotient $V/L$. For $x\in X\cap L$ and $y\in Y$, replace $y$ by a lift in $X$ of the same projection to get $M(x,y)=0$. By symmetry the cross pairing descends to $V/L$. It is alternating since equal projections differ by a vector in $L$.
Every alternating form lifts by putting zero diagonal blocks on $X\oplus Y$ and extending with zero restriction to $L$ (the restrictions agree on the intersection). The kernel pairs the two complements of $L\cap(X+Y)$ in $L$ and $X+Y$, of dimensions $c,b$, giving $bc$ parameters and maximum rank $2\min(b,c)$.
For generic independence, specialize the projected endpoint pairs to all distinct basis wedges. For bent cuts start with $e_1\wedge e_2,e_1\wedge e_3$. Pure fans and grids failed exactly when dependent. A pure success is $K_{15,9,7}-M_3$ at $d=12$, giving $(6,4,60)$.

## B · Odd-rank Hendrickson counterexamples

In $K_{n_1,n_2}$ add cliques of sizes $2\le r_i<n_i$ within their respective parts. Set $D=d+1$, $d\ge6$, $(n_1,n_2)=(D+b_2,D+b_1)$, $1\le b_1\le b_2$, $c=r_1+r_2-D\ge1$ and $2b_1+c<m$.
Require **$r_i>c$** and $(r_1-c-1)(r_2-c-1)=1+b_1+b_2$, so both factors are positive. The prediction is $s=b_1b_2+\binom{c+1}{2}$ and $\rho=2b_1+c<m$, odd exactly for odd $c$. Thus the proposed graphs are redundantly rigid and $(d+1)$-connected while failing generic global rigidity.

All 88 had rigidity rank $dN-\binom D2$, connectivity $n_2$, zero coloops and unchanged rank in all 17,519 edge deletions per field. The 60 odd cases contributed 11,949 deletions and ranks $3,5,7,9,11$ with multiplicities $17,20,12,8,3$. For $d=6$, $(n_1,n_2)=(8,8)$, $(r_1,r_2)=(3,5)$, both fields gave $(s,\rho)=(2,3)$, connectivity 8 and rank 75 after each of 77 deletions.

**Every odd rank.** Take $b_1=b_2=1$, odd $c\ge1$, $d=c+5$ and $(r_1,r_2)=(c+2,c+4)$. The formula gives $\rho=c+2\in\{3,5,7,9,\ldots\}$. Choosing $c=2$ instead gives rank 4 at $d=7$.

**Equation-only failure.** At $d=6$, $(n_1,n_2)=(16,9)$, $(r_1,r_2)=(12,8)$, $(b_1,b_2,c)=(2,9,13)$, the factors are $-2,-6$. Both fields gave $s=109$, $\rho=18=m$ versus 17, with all 238 deletions rigid.
This attains minimum $N=25$ for negative factors. Write $r_1=D+u,r_2=D+v$. Then $b_1+b_2=u+v+uv$ and $uv>2b_1\ge2(v+1)$. For $v=1$, $v=2$ and $v\ge3$, the lower bounds on $u$ are 5, 4 and 3 respectively, giving $N\ge14+11$.

**Proof route.** In the [Sun–Ye quadric test, Prop. 5.3](https://arxiv.org/pdf/1011.3208#page=7), vanishing on both homogeneous clique spans leaves $(r_1-c)(r_2-c)=m-c$ mixed coefficients. The $m-c$ generic remaining points separate them. Rigidity and the edge count then exhaust the stress space.
Prove rank addition by independence of the affine dependence spaces on the two parts and the combined clique ($r_i\le d$). The bipartite and clique blocks have ranks $2b_1$ and $c$ and together support every edge. Trivial intersection of matrix spaces alone would not prove this.

## Novelty and reproduction

**N0** covers the [global rank criterion](https://arxiv.org/pdf/0710.0926#page=3), [complete bipartite case](https://arxiv.org/abs/2105.01389) and the six-dimensional graph. [Sun–Ye §7](https://arxiv.org/pdf/1011.3208#page=12) already identify $C_{3,3,5,5}$, whose attachment to $K_8$ gives that graph. **N1** covers the attachment extension and pure linear-algebra lemma. **N2 candidates** are the full single-edge classification and exact odd-rank law. Priority remains open.

The C oracle eliminates $R_d^\top$ over $10^9+7$ and $10^9+9$, checks support on a kernel basis and takes the largest rank of three equilibrium-checked random stresses per nonzero space. All 65,291 paired outputs agreed. The global check compares the prediction to sampled $\rho=m$.
Run here with assertions enabled (recorded Python 3.14.8). The first command rechecks the saved rows. The next two reproduce the full experiment and write `astra_results.csv`.

```sh
python3 -B -c 'import astra_guillotine_rigidity2 as a; a.generate(); a.compare(open("test.raw"), write=False)'
gcc -O3 -std=c11 -Wall -Wextra -fopenmp astra_guillotine_rigidity2.c -o astra_r2
OMP_NUM_THREADS=8 python3 astra_guillotine_rigidity2.py
sha256sum astra_guillotine_rigidity2.c astra_guillotine_rigidity2.py
```
```text
5e43aff6c1e724c7c7630975ab41a3b86ad44a4933291e6d0695c53d62778288  astra_guillotine_rigidity2.c
2e5c6507fad5f8577814e9aa94265c970182e3dc4e988094cef3dcbcc6645f40  astra_guillotine_rigidity2.py
```
