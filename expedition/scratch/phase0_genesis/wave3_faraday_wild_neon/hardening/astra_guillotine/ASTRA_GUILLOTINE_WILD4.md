# ASTRA WILD4 | Independent exact audit

| Theorem | Verdict | Novelty | Finding |
|---|---|---|---|
| 1 | `SURVIVED_REFINED` | N1 | Universal torsion-freeness holds. The rank formula needs the empty case. |
| 2 | `SURVIVED_SHIP_MATH0` | N2 | The exact signed minimum is eight vertices, attained by a twisted torus. |
| 3 | `SURVIVED_SHIP_MATH0` | N2 | Star-0 reduction and the exact group on $K_{17}$ hold. A smaller $K_{11}$ witness also works. |
| 4 | `SURVIVED_REFINED` | N1 | All finite real inputs eventually have period one or two. The transient example uses the exchange matrix. |

## 1. Complete signed graphs
For an ordered simplex the final deletion carries the final edge sign. Switching by $\tau$ multiplies its generator by $\tau(v_{\rm last})$, cancelling the switch on that face. This gives an integral chain isomorphism.
Switch the 0-star positive and let $H$ consist of negative edges. Keep $s_v=e_{0v}$ and replace $e_{uv}$ off the star by $e_{uv}-s_v+\sigma_{uv}s_u$. This unitriangular change has determinant one.
Positive replacements bound cone triangles. Negative replacements have boundary $2[0]$, so cycles require coefficient sum zero. Mixed balanced triangles identify negative edges spanning induced paths of length two.
These differences form the oriented incidence matrix of the Gallai graph $\Gamma(H)$. A spanning forest identifies generators within components by unit pivots, leaving the kernel of summation on components.
Thus $H_1^\sigma(K_n,\sigma)\cong\mathbb Z^{\max(0,c(\Gamma(H))-1)}$. For $E(H)=\varnothing$ the group is zero. The unqualified exponent would be $-1$.

## 2. Minimum over signed simple graphs
The earlier census extended every graph by every vertex neighbourhood, canonicalised labels and checked orbit mass $2^{\binom n2}$. Fixing a positive spanning forest leaves all $2^{m-n+c}$ chord assignments.
For $n=1,\ldots,7$ the graph counts were $(1,2,4,11,34,156,1044)$ and switching counts $(1,2,5,24,220,4562,197629)$. All 202,443 cases had zero torsion hits, including empty triangle sets.
The figures 156 and 4,562 refer to $n=6$ alone. Integer Smith factors of $\partial_2$ suffice since $\operatorname{coker}\partial_2/H_1^\sigma\cong\operatorname{im}\partial_1$ is free.
On $\mathbb Z/8$ omit antipodal edges, sign distance one positive and distances two and three negative. The balanced complex has $(8,24,16,0)$ cells, circular links, two faces per edge and ordinary top rank one. It is a torus.
The twisted boundaries compose to zero and have nonzero Smith diagonals $(1^7,2)$ and $(1^{15},2)$. Thus $(H_0^\sigma,H_1^\sigma,H_2^\sigma)=(\mathbb Z/2,\mathbb Z/2,0)$.
The earlier census found 12 hits among 131,072 switch classes on $K_{2,2,2,2}$. Relabelling this witness and normalising the forest independently regenerates 12 distinct tori.

## 3. Integral Star-0 reduction
Subtract cone triangles to clear the positive coordinates of each noncone triangle. Cone tetrahedra kill the shifted all-positive triangles with unit pivots. The remaining triangles give the oriented edges of $\Gamma(H)$.
A balanced tetrahedron off the star has negatives forming a cut. The empty cut contributes zero after elimination. The $1+3$ and $2+2$ cuts give induced claws and squares.
The alternating boundary, with last coefficient $-\sigma_{wx}$ on $[u,v,w,x]$, uses each surviving polygon edge once. Since $\partial_2\partial_3=0$, its signs orient a cycle up to global reversal.
Filling precisely these triangles and squares gives $H_2^\sigma(K_n,\sigma)\cong H_1(\Sigma(H);\mathbb Z)$.
For the vertex-face incidence graph of the six-vertex projective plane, $\Sigma$ has 90 edges, 70 triangles and 15 squares. The original complex has $(17,136,410,625)$ cells.
Here $\operatorname{rk}\partial_2=119$ and $\partial_3$ has Smith diagonal $(1^{290},2)$, hence ranks 291 over $\mathbb Q$ and 290 over $\mathbb F_2$. The free rank is $410-119-291=0$ and $H_2^\sigma=\mathbb Z/2$.
Any inference of minimality at 17 is `FALSIFIED_COUNTEREXAMPLE`. The $K_{11}$ signing in `torsion_examples()` gives $95-44-51=0$ and Smith diagonal $(1^{50},2)$ for $\partial_3$.

## 4. Real signed tropical flows
Write $u=x_1-x_2$. Each output row is $a_{i1}-b_{i1}+\max(u,p_i)-\max(u,q_i)$ with $p_i=a_{i2}-a_{i1}$ and $q_i=b_{i2}-b_{i1}$. Ties give equal values. The difference $f$ is bounded and continuous.
For ramps of the same direction after subtraction, $f^2$ is nondecreasing with slopes $0,1,2,4$. Its iterates converge monotonically. Near the limit a flat piece lands there and any other slope prevents strict approach.
Opposing ramps give a 1-Lipschitz map with a fixed point $a$. Radii $r_t=|u_t-a|$ decrease to $r$. Each recurrent limiting side $a\pm r$ maps to radius $r$ by continuity.
Eventually only those sides occur. At excess $\epsilon=r_t-r$, local slopes $0,\pm1$ give next radius $r$ or $r_t$, since dropping below $r$ is impossible. For $r=0$ the options are directly $0,\epsilon$.
Thus the radius stabilises in finite time on at most two points. The full state depends only on the previous difference and inherits the period.
Take $I$ the ordinary identity and $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. The output is $(s,-s)$ for $s=\max(-1,\min(1,u))$. Swapping matrices negates it.
From $(2^{-K},0)$ the magnitude doubles to one at step $K$, then reaches two at $K+1$. This first enters the fixed point or swapped two-cycle, so $T=K+1$. All-ones $J$ instead gives $T=1$ for $(I,J)$.

## Novelty and scope
Grades are provisional. N0 denotes known ingredients, N1 a refinement and N2 a candidate new result. [Zaslavsky's switching theory](https://arxiv.org/abs/1303.3083) and [Gallai graphs](https://arxiv.org/abs/1312.3072) are N0. The integral polygon reduction is the distinctive step.
The [12 labelled tori](https://www.mdpi.com/2073-8994/13/8/1418) are N0. The signed minimum concerns twisted coefficients and balanced faces, outside [Adamaszek's unsigned classification](https://arxiv.org/abs/1208.3892).
[Linial–Meshulam](https://doi.org/10.1007/s00493-006-0027-9), [Kahle](https://arxiv.org/abs/math/0605536) and [Costa–Farber](https://arxiv.org/abs/1312.1208) study random complexes. [Switching max-plus systems](https://doi.org/10.1007/s10626-011-0123-x) use mode-dependent linear updates. These comparisons establish no priority claim.

## R4 receipt | Python 3.14.8
The earlier log `astra_guillotine_wild4.log` (items 42, 50, 55, 76) records the censuses and 45,927 ternary trials with period counts (33,387, 12,540). Heavy sweeps were left behind `--full` and were not repeated.
Fast mode checked 1,127 ternary cases, 100 degeneracies, 2,000 fully irrational cases (1,280 fixed, 720 two-cycles) and $K=0,\ldots,20,100,300,1024$, plus the signed witnesses and local orientations.
AST audit found 0 floats, 0 true divisions and 0 bare asserts. All three runs returned RC=0 with empty stderr and byte-identical 942-byte stdout ending in PASS.

```sh
python3 -I -B verify_wild4_guillotine.py           # 548 ms
python3 -I -O -B verify_wild4_guillotine.py        # 558 ms
python3 -I -B -W error verify_wild4_guillotine.py  # 587 ms
sha256sum verify_wild4_guillotine.py
d9de19902464e6e7f7ca3211b3d4d655c7a46c1673c110f1ff035bb5d2290dcb  verify_wild4_guillotine.py
# stdout SHA-256 e12c5ec8c208e1aadbf029c76235c9e9fc01069faa21cac676d4cdebfe1f5f85
```
