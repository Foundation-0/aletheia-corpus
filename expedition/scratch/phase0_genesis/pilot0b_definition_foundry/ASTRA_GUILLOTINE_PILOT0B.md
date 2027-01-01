FALSIFIED_COUNTEREXAMPLE
=======================

**Independent oracle SHA-256** `fb12a96795bea14c58bb71c2da7c6f235a0167be961ae5af3b62414622f46317`  
Run [astra_guillotine_pilot0b.py](astra_guillotine_pilot0b.py) with `python3 -I -B astra_guillotine_pilot0b.py`. Standalone integer and rational arithmetic, CPU only, exit 0 in 2.14 s wall time.  
**Recommendation** `RETAIN_AS_ENGINE_LENS`. T2(3) fails at its stated endpoint $m=3$. All three zero-shot predictions hold for the specified examples. The corrected framework merits at most `USEFUL_UNIFICATION_PARTIAL_NOVELTY` (N1). The five-wall reduction fails.

## Exact cube results

On the cube $V_k=P^{(k)}$ spans Walsh characters of degree at most $k$. Write $Z$ for parity, $t$ for the number of minus signs and $S=\{t\le1\}$. The weighted Gram $G_k$ on this basis has nullity $h_k=\dim(V_k\cap K_k)$, unchanged by nonzero rescaling. Profiles start at $k=0$.

| Weights over $\mathbb Q$ | $m$ | Hull dimensions | Finding |
|---|---|---|---|
| Seven 1s and $-1/7$ | 3 | 0,0,1,0 | $h_1=0$ yet $h_2=\dim K_2$ |
| PEC $Z/(3+2t+16\,1_{\{t=0\}})$, raw mass $-16048/65835$ | 4 | 0,0,4,0,0 | Gram ranks 1,5,7,15,16 |
| Reciprocal PEC | 4 | 0,4,0,0,0 | Duality holds |
| Harmonic case $w^{-1}=(1^{\times10},(-1)^{\times5},-5)$ | 4 | 0,1,1,1,0 | Rank 14 of 15 |
| $Z/(1+2t)$ | 4 | 0,1,5,1,0 | Dropping $h_1=0$ permits 5 |
| $1_S$ | 4 | 0,0,6,10,11 | Zero weights violate nondegeneracy |
| Arbitrary invertible symmetric control | 4 | 0,0,5,1,0 | Dimensions alone permit 5 |
| $Z+2\,1_S$ | 5 / 6 | 0,0,10,0,0,0 / 0,0,15,15,0,0,0 | Carbon §5 conjecture fails |

**Reciprocity.** Assume characteristic different from 2 and full support. Orthogonality of Walsh characters and complementation of subsets give $V_k^\perp=ZV_{m-1-k}$ for the ordinary dot product when $0\le k<m$. Thus $K_k(w)=(Z/w)V_{m-1-k}$. Multiplication by $wZ$ bijects the two hulls at $(k,w)$ and $(m-1-k,1/w)$, with inverse $Z/w$. In particular $h_{m-1}=1$ exactly when $\sum_x1/w_x=0$. This is [Cartesian evaluation duality, Thm 2.3](https://arxiv.org/pdf/1805.07018#page=6) on the sign cube over finite fields. The argument also covers $\mathbb Q$.

**Fatal endpoint.** At $m=3$ the first row gives $G_1=8I-(8/7)vv^T$ with $v^Tv=4$, hence determinant $8^4(3/7)$. Its reciprocal mass vanishes. Normalizing by the nonzero mass $48/7$ preserves the contradiction.  
**Forbidden-5 proof.** At $m=4$, $h_2=5$ iff $h_1(1/w)=5$ iff the entire inverse-weight $V_1$ Gram vanishes. Products of two affine probes span $V_2$, so this is equivalent to $1/w\in V_2^\perp=ZV_1$. Then $Z/w$ is nonzero in $V_1\cap K_1(w)$. Thus $h_1=0$ forces $h_2\le4$.

**Sharpness.** In fact $h_2=4$ iff $1/w=Z\ell+c\,1_{\{x\}}$ for affine $\ell$ and $c\ne0$. The rank-one Gram for $1/w$ has constant diagonal $c$, necessarily nonzero by its two-by-two minors. Thus it equals $cvv^T$ with $v=(1,x)^T$ and $x$ a sign vector. Subtract its point mass and apply the zero-Gram criterion. The converse follows by addition. For $w=Z/(2t+1_{\{t=0\}})$, $\det G_1=2/27$, so 4 is sharp in characteristic zero and every characteristic above 3.

**Larger cubes.** For every $m\ge5$ over $\mathbb Q$, the sharp maximum under $h_0=h_1=h_{m-1}=h_m=0$ is $\binom m2$. Nesting forces $\operatorname{rank}G_2\ge m+1$. For $w=Z+2\,1_S$, parity kills all moments through degree four. Evaluation on the affine frame $S$ has rank $m+1$ already at degree one, so both Gram ranks equal $m+1$. Mass and reciprocal mass are $2(m+1)$ and $2m-2/3$. Full support gives $h_m=0$. This also repairs T2(3) for $m\ge5$ since $\dim K_2\ge d_2$.

The search covered every sign vector and every binary support mask on 16 sites via 402 orbits under coordinate flips and permutations, including 2,048 RM(2,4) signs and 896 bent signs. There were zero violations under the stated four-qubit hypotheses. Each field also received 256 seeded full-support and 256 masked trials. Counts below concern the exhaustive masks only.

| Field | Signs with $h_1=0$ | Of these with $h_2>0$ | Binary supports with $h_1=0,h_2=5$ | With $h_1=0,h_2=6$ |
|---|---:|---:|---:|---:|
| $\mathbb Q$ | 27826 | 0 | 7408 | 3008 |
| $\mathbb F_3$ | 26482 | 0 | 6496 | 2992 |
| $\mathbb F_5$ | 27826 | 0 | 7248 | 3008 |
| $\mathbb F_7$ | 27442 | 0 | 7392 | 3008 |

Signs are self-reciprocal, explaining the zeros and settling all full-support $\mathbb F_3$ weights. For the control, pair five quadratics with the five higher modes by exchange blocks and use identity elsewhere. Unequal squared norms of Walsh characters contradict $\tau(\chi^2)=\tau(1)$.

## Rings

For $n=2r$, set $w_j=(-1)^j a_j$ with $0\le j<n$. Every column satisfies $w_{n-1-j}=-w_j$. The oracle expands each Gram entry as multiplication in $\mathbb Q[X]/(\Phi_n)$ and divides the rational rank by $\varphi(n)$. Entries below start at $k=1$ and end at $r$.

| $r$ | $a_j=1$ | Double $a_0,a_{n-1}$ only | $a_j=1+\min(j,n-1-j)$ |
|---:|---|---|---|
| 2 | 1,0 | 1,0 | 1,0 |
| 3 | 3,1,0 | 1,1,0 | 1,1,0 |
| 4 | 3,3,1,0 | 1,1,1,0 | 1,1,1,0 |
| 5 | 3,5,3,1,0 | 1,3,1,1,0 | 1,1,1,1,0 |
| 6 | 3,5,5,3,1,0 | 1,3,3,1,1,0 | 1,1,1,1,1,0 |
| 7 | 3,5,7,5,3,1,0 | 1,3,5,3,1,1,0 | 1,1,1,1,1,1,0 |
| 8 | 3,5,7,7,5,3,1,0 | 1,3,5,5,3,1,1,0 | 1,1,1,1,1,1,1,0 |
| 9 | 3,5,7,9,7,5,3,1,0 | 1,3,5,7,5,3,1,1,0 | 1,1,1,1,1,1,1,1,0 |

**Exact scope.** Modes $[-k,k]$ modulo $2r$ pair under staggering precisely when their sum is $r$ modulo $2r$. The Gram is $2r$ times a partial permutation matrix and vanishes for $2k<r$. Counting unmatched modes gives $\min(2k+1,\max(0,2r-1-2k))$. The balanced $C_6$ profile $(2,-1,1,-1,1,-2)$ already breaks universality.
For $r\ge3$, the entire formula actually forces real nowhere-zero weights to be proportional to $((-1)^j)_j$. For odd $r$, zero Gram at $k=(r-1)/2$ kills every Fourier coefficient except mode $r$.
For even $r\ge4$, the ordinary orthogonal complement of the band at $k<r$ is the band at $r-1-k$ shifted by $r$. Hence the same reciprocal argument applies. The two central hulls of dimension $r-1$ force zero Gram at $r/2-1$ for both $w$ and $1/w$. Each has frequencies only $r,r\pm1$. Removing staggering gives Laurent polynomials of degrees $-1$ to $1$ whose product is 1 on $2r>4$ roots, hence identically. Laurent units are monomials and reality forces exponent zero.

## Graphs and prior invariants

Both graphs have parameters $(16,6,2,2)$, spectrum $6^1,2^6,(-2)^9$, identical stable pair colors and 32 triangles. For the projector $E=(2A+4I-J)/8$, $\sum_{ij} E_{ij}^3=\|C_3\|^2=3/4$ on both.

| Graph | Minimum over $\mathbb Q,\mathbb R$ | Over $\mathbb C$ | Common neighbors of a triangle | Local adjacency cube trace | Ordered triangle tensor on $E_2$ |
|---|---:|---:|---:|---:|---|
| Rook | 2 | 2 | 1 | 12 | $8C_3$ |
| Shrikhande | 4 | 2 | 0 | 0 | $4C_3$ |

**Certificate.** Label Rook by $(\mathbb F_2^2)^2$ and use the two triples of nonzero axis frequencies. On $\mathbb Z_4^2$ use Shrikhande steps $\pm e_1,\pm e_2,\pm(1,1)$ and frequency triples $T=\{(1,0),(0,-1),(-1,1)\}$ and $-T$. In each case these six characters span $E_2$. Exactly the permutations of the two triples sum to zero, giving twelve entries 16 and all others zero.
Each slice therefore has two hollow symmetric $3\times3$ blocks with the three corresponding coefficients off diagonal, up to scale. Any active block has a principal minor $-a^2\ne0$. A single character attains rank 2 on Rook. Shrikhande blocks are conjugate for real inputs, forcing both active. A character’s rational real part attains 4. Complex inputs can activate either block alone.

**Relabeling.** $C_3(z,u,v)=\langle E(z\odot u),v\rangle$ on $E_2$, exactly the [Norton product](https://arxiv.org/pdf/2101.05711#page=5) paired with $v$. The oracle checks $\sum_{ijk}A_{ij}A_{jk}A_{ki}z_i u_j v_k$ on all 216 basis triples, giving the last column. Abstract Bose–Mesner intersection and Krein parameters coincide.
[Joint 3-WL](https://mathworld.wolfram.com/Weisfeiler-LemanAlgorithm.html) sees the fourth vertex of a clique. The [Terwilliger algebra](https://arxiv.org/abs/2102.00105) contains the local adjacency $E_1^*AE_1^*$, giving $2K_3$ versus $C_6$. Agreement on this pair does not imply equivalence. Taking the Cartesian product of each graph with $K_4$ preserves the local distinction but makes both second-eigenspace minima 2. Both factors have spectral gap 4, so this eigenspace is the sum of the two factor eigenspaces lifted separately. Mixed cubic terms vanish by zero means. The $K_4$ summand has one Rook block.

## Walls and novelty

| Claim | Independent finding |
|---|---|
| W1 | The symmetric example has true tangent rank 3, augmented ranks 5,6 and 0 of 64 fixed lifts. Lifting a fixed decomposition needs the target defect $(T-\sum\hat a_i)/2\bmod2$ in the actual differential image. For unsigned squares of $(1,0),(1,1)$ the augmented space is full, yet 0 of 256 pairs lift the binary target. A zero first diagonal mod 4 forces both first entries even, contradicting off-diagonal 1. |
| W2 | Grid ranks 3,6,8 give deficits 0,0,1. The cubic polynomial kernel has dimension 2 from $x^3-x,y^3-y$. The left kernel $K_3$ has dimension 1. The deficit records a Hilbert function shortfall and supplies no general rigidity count. |
| W3a | Shifted moments of $\{0,4,5\}-\{1,2,6\}$ are $0,0,0,-36$. Invisibility through $d$ means membership in $K_d$. Excluding $K_{d+1}$ adds first detection at $d+1$. |
| W3b | $\det G=-16/9$, restricted rank 3, hull 1. Orthogonal reflection needs a nondegenerate hyperplane. Pointwise trace pairings are diagonal, so this $G$ needs another product. With $y=x+c,u=G^{-1}\mathbf1$, moving by $su$ changes each squared distance by $2s(\mathbf1^Ty-1)+s^2\mathbf1^Tu$. Isotropy gives a full line only on $\mathbf1^Ty=1$. |
| W4 | Signed and unsigned totals 0 and 18. The separating twist gives dimensions 2,4,4, already full at order two. Repeating $\chi$ gives 1,2,2. Interpolation requires joint separation. No walk growth or isolated resonance follows. |
| W5 | No commutative product or observation map on $M_8^*$ is supplied. In $\mathbb Q^{64}$ a 59-plane constant on the first six coordinates stays 59, whereas one containing $(1,\ldots,64)$ generates 64 by Vandermonde. Both admit 55-subplanes. The proposed five silent directions are extra input. |

**W1 information loss.** For $i=2,3,4$ take $u_i=e_1+e_i$ and either $v_i=u_i$ or $v_i=e_{i-1}+e_i$. Both bilinear decompositions $\sum u_iv_i^T$ have the same even-total tangent hyperplane in $\mathbb F_2^{16}$. Their carries have weights 1 and 2. Only the second lifts to its canonical target. The triple lacks the marked summands and any path relation.

**T3.** With symmetric invertible $G$, 2 invertible and $c_0\ne0$, constant, linear and quadratic terms of the ambient exterior derivative force $GA$ symmetric, $b=0$ and $x\wedge Ax=0$, hence $A=\mu I$. Curl ranks in four variables are 15/16 linear, 9/10 symmetric and 19/20 affine. A four-plane needs to contain $I$ to split $1+3$. On the shell the pulled-back gated form vanishes identically.

**T1.** Bordering a Gram matrix by $\delta$ rows and columns increases rank by 0 through $2\delta$. This proves the leap bound over any field and summation gives both envelopes. The oracle also checked all 1,024 symmetric binary forms of size four. This applies to any nested spaces, including Jordan towers.

**Decision.** Products give [Schur powers and Hilbert functions](https://arxiv.org/pdf/1312.0022#page=11) for unital evaluation probes. In general, taking monomials of degrees $1,\ldots,k$ in a probe basis gives restricted [moment matrices](https://arxiv.org/pdf/1609.05720#page=18) with entries $\tau(p^{\alpha+\beta})$. Their ranks are $d_k-h_k$ and $C_3$ is the third moment. The control excludes a dimensions-only explanation. These reductions and the false endpoint leave no basis for N2 escalation.
