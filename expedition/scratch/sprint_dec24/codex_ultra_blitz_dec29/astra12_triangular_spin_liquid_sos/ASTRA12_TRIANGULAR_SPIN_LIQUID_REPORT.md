# ASTRA-12 | Exact lower bounds on the triangular spin-½ antiferromagnet

## Result

For **every periodic $L\times L$ triangular torus with $L\ge4$** and the **infinite two-dimensional thermodynamic limit**, the following per-site inequalities hold in units of $J_1=1$. Each displayed decimal in the result tables is an exact rational. The Hamiltonian counts each undirected bond once, with $\mathbf S=\boldsymbol\sigma/2$.

| $g$ | Lower bound per site | Numerator over $10^9$ | Reduced rational |
|---:|---:|---:|---:|
| 0 | **-0.574508914** | -574508914 | -287254457/500000000 |
| 1/16 | **-0.553303382** | -553303382 | -276651691/500000000 |
| 1/8 | **-0.535964291** | -535964291 | -535964291/1000000000 |
| 3/16 | **-0.538835095** | -538835095 | -107767019/200000000 |

The two flagship inequalities clear the requested thresholds by **0.000491086** at zero and **0.004035709** at $1/8$. Neither stretch goal was reached.

The same certificate covers every real coupling between the four knots. In the next table use $e_0(g)\ge c+mg$, including either endpoint.

| Closed interval | Intercept $c$ | Slope $m$ |
|---:|---:|---:|
| $[0,1/16]$ | -0.574508914 | 0.339288512 |
| $[1/16,1/8]$ | -0.570642473 | 0.277425456 |
| $[1/8,3/16]$ | -0.530222683 | -0.045932864 |

These are one-sided energy inequalities. They imply no phase identification, spectral gap, long-range order, chirality or location of a transition. The literature comparison does not establish worldwide priority or optimality.

## Proof

### Coordinates, exchange and normalization

Use axial coordinates with squared distance $q(x,y)=x^2+xy+y^2$. Write
$$
 D_1=\{(1,0),(0,1),(1,-1)\},\qquad
 D_2=\{(1,1),(2,-1),(1,-2)\}.
$$
These contain one representative for each opposite pair of nearest and next-nearest directions. The Hamiltonian is
$$
 H_L(g)=\sum_{x\in\mathbb Z_L^2}\sum_{a=1}^2 J_a
 \sum_{d\in D_a}\mathbf S_x\cdot\mathbf S_{x+d},\qquad (J_1,J_2)=(1,g).
$$
The two-spin swap $P_{ij}$ equals $2\mathbf S_i\cdot\mathbf S_j+I/2$, by its singlet and triplet eigenvalues. A matching $w$ of between one and four disjoint pairs gives the Hermitian involution $P_w=\prod_{ij\in w}P_{ij}$. The additional multi-spin operators cancel as whole permutation products.

Let $C=\{0,1,2,3\}^2$ with index $4x+y$, and $D=64\cdot10^9$. At $g=k/16$, read the corresponding case in `certificate/meta.json`. Each `terms` entry contains an integer $a_w$ and a flattened list of endpoint indices, paired consecutively. Include each **distinct** image under interchange $(x,y)\mapsto(y,x)$ and inversion $(x,y)\mapsto(3-x,3-y)$ once with that same coefficient. Together these maps generate four spatial permutations. This specifies the entire operator
$$
 K_g=D^{-1}\sum_w a_w P_w-\tfrac34(1+g)I.
$$
The field `b` gives $b_g=\texttt{b}/10^9$. All auxiliary weights, including negative ones, are integers divided by $D$.

### Translation identity with no boundary correction

For $R(x,y)=(-y,x+y)$, $F(x,y)=(x+y,-y)$, take $A=R^jF^h$ with $0\le j<6$ and $h=0,1$. Denote by $\iota_{x,A}$ placement at $x+AC$, extended by identities on the other spins. Then
$$
 \boxed{\displaystyle H_L(g)-L^2 b_g I =
 \frac1{12}\sum_{x\in\mathbb Z_L^2}\sum_A
 \iota_{x,A}(K_g-b_g I).}
$$
Here is how the finite arithmetic establishes the identity for every size.

1. Each map has determinant $\pm1$, integer inverse and preserves $q$. The four axial coordinates in each direction are distinct modulo every $L\ge4$, so all twelve images embed injectively. Even when a rotated coordinate spans more than $L-1$, the inverse map proves injectivity. The twelve signed physical displacements are nonzero and distinct modulo four, verified directly. For $L\ge5$ their component differences have absolute value at most four. Thus the physical shells have the stated bond counts.
2. For every singleton word, take the endpoint difference after placement by each $A$, choosing the lexicographically larger of the difference and its negative. In this sum **before division by 12**, the checked total is $6D$ at each member of $D_1$, $6Dg$ at each member of $D_2$, and zero at each other displacement. Fixing the origin of one endpoint gives one translate for every bond of the selected direction. Hence the swap coefficients are $1/2$ and $g/2$. The constant per site cancels the identity contributions from the swaps, since there are three undirected bonds per site per shell. The checker also tests $\sum_{|w|=1}a_w=3D(1+g)/2$.
3. For all larger matchings subtract the lexicographically least **site** from all endpoints, sort within pairs and then sort the pairs. Every resulting key has sum zero over the twelve images and all terms. This test retains orientation and the entire pairing, so it cancels all translated products, including the two-body or constant parts of their spin expansions. Every grouping is done in $\mathbb Z^2$ before reducing modulo $L$. Any later coincidences among groups on a small torus preserve the identities, including any translation stabilizers. No division by a finite orbit size occurs in the translation sum.

Here the word columns count distinct matchings after spatial expansion. The last two columns count vanishing coefficient sums, one per auxiliary displacement or per translated matching shape.

| $g$ | Stored orbits | Pairs | 4 spins | 6 spins | 8 spins | Long pairs | Matching keys |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 15321 | 115 | 4518 | 49170 | 6798 | 21 | 57048 |
| 1/16 | 1205 | 115 | 4518 | 0 | 0 | 21 | 3414 |
| 1/8 | 15321 | 115 | 4518 | 49170 | 6798 | 21 | 57048 |
| 3/16 | 1205 | 115 | 4518 | 0 | 0 | 21 | 3414 |

### Reduction to eight exact blocks

Every swap commutes with the diagonal action of SU(2), hence so does $K_g$. Sixteen spin halves contain only integral total spins. Every such multiplet has a nonzero $S^z=0$ weight. Equivalently, the eigenspace of any eigenvalue is an SU(2) representation and contains this weight. It suffices to prove positivity on the $\binom{16}{8}=12870$ bit strings of weight eight. This is a statement about a local operator on the full tensor product, with no assumption on the magnetization or translation symmetry of the bulk ground state.

The two spatial permutations commute with bit complementation on this space. Together they give a group $G\cong(\mathbb Z/2)^3$. Each character is specified by three signs in the order interchange, inversion and complementation. The checker constructs a column for each orbit and character by summing $\chi(h)|hs\rangle$ over $h\in G$, omitting a zero sum and otherwise dividing by the coefficient at the representative $s$. Every surviving column has entries $\pm1$ on its support and squared norm equal to the support size. The checker verifies the generator actions, orthogonality of all intersecting pairs of columns, disjoint supports within a character and complete dimension. It compares the recomputed basis commitments to the metadata.

In lexicographic order with $+$ first the dimensions are **1687, 1623, 1568, 1632, 1612, 1548, 1568, 1632**. No character is dropped. Distinct characters are orthogonal under every invariant operator by applying a distinguishing generator to both sides of the matrix element. Invariance follows from the checked spatial orbit weights and from complementation commuting with every swap.

Let $V$ be one block's non-normalized column matrix. The exact symmetric integer target is
$$
 M=V^\top D(K_g-b_g I)V.
$$
For column $v_i$ based at $s_i$, row $i$ is $\lVert v_i\rVert^2$ times the row at $s_i$ of $D(K_g-b_g I)V$. Indeed all bra terms contribute identically, as the sign on the bra cancels that on the ket. The representative row of the operator is computed by sending $s_i$ through each matching, adding its coefficient at the image, and subtracting $3D(16+k)/64+64\,\texttt{b}$ at $s_i$. The implementation uses disjoint 16-bit lanes to permute the bits of a string by all words in parallel. One representative row is reused for the surviving characters. Its dot products with signed columns reconstruct the lower triangle. Real symmetry determines the upper triangle.

### Integer square roots and strict residuals

For every block the binary consists of the columns of an upper triangular integer matrix $U$ in increasing column order. Column $j$, numbered from zero, stores rows $0,\ldots,j$ as signed 64-bit little-endian integers. There is no header or padding. File length is $4n(n+1)$ bytes. The verifier checks every positive diagonal root and constructs the **entire** residual
$$
 B=2^{40} M-UU^\top,\qquad
 \delta_i=B_{ii}-\sum_{j\ne i}|B_{ij}|>0.
$$
The residual has an explicit SOS. For arbitrary complex $z$,
$$
 2^{40}z^*Mz=\lVert U^\top z\rVert^2+
 \sum_i\delta_i|z_i|^2+
 \sum_{i<j,\ B_{ij}\ne0}|B_{ij}|\,
 |z_i+\operatorname{sgn}(B_{ij})z_j|^2 .
$$
Thus no error from the proposal step is discarded. The integer roots are those of the proposed triangular factor. The verifier proves the target positive by this exact decomposition. The integer triangle alone need not equal an exact Cholesky factor of the scaled target. Strict positivity also implies positivity of all exact ordinary elimination pivots by the ratios of leading principal minors.

The Gram calculation uses base $2^{96}$. An integer vector $x$ is encoded as $\sum_i x_i 2^{96i}$, with a bias of $2^{95}$ per lane added for byte conversion and removed algebraically. For row $i$, each contributing column is multiplied by $U_{ij}$ and includes at least its prefix through row $i$. Extra lanes above row $i$ are multiples of $2^{96(i+1)}$ and vanish when the row is finally read. The code enforces $n\le2048$, $|U_{ij}|<2^{41}$ and $|M_{ij}|<2^{44}$. Each retained residual entry is therefore bounded in absolute value by $2^{93}+2^{84}<2^{95}$. Adding the bias and taking the indicated low bits decodes every signed entry uniquely. Python integers perform all intermediate operations without overflow. Row sums include both appearances of every off-diagonal element. Hashes bind the release files and do not replace the matrix tests.

Across 32 blocks the verifier checks **51,480 positive roots** and all residual margins. The minima below use the unnormalized integer scales in the files.

| $g$ | Roots | Least root | Least residual margin |
|---:|---:|---:|---:|
| 0 | 12870 | 168066612185 | 3955695459781703 |
| 1/16 | 12870 | 70226983890 | 4000849475176669 |
| 1/8 | 12870 | 78551145018 | 4008192755953771 |
| 3/16 | 12870 | 26421219159 | 3993142892645254 |

**Slack in the certified inequalities.** Each column of $V$ has at most eight entries of magnitude one, and $V^\top V$ is diagonal. Thus the least residual margin also certifies a strictly positive margin over every printed bound. In particular,
$$
 7\cdot 2^{40}\cdot 64\cdot8 = 3940649673949184 < 3955695459781703 \le \min_i \delta_i
$$
over all four cases. It follows that $K_g\succ(b_g+7/10^9)I$ at each knot. The same additive improvement applies to the chords and survives in the limit, since the gap between the two integers above is uniform. This is a corollary of the displayed residuals. The metadata, factor recurrences, tables and interactive plot all use the original $b_g$.

### Thermodynamic limit and interpolation

The block proof implies $K_g\succeq b_gI$ on all sixteen spins. Every summand in the boxed identity is positive semidefinite, giving $E_0(L,g)\ge L^2b_g$. The same local identity works for any state on the infinite lattice after translation averaging, or by a direct boundary estimate. In a side-$L$ open square, summing full translated clusters leaves only a strip of fixed width and $O(L)$ terms. Every term has bounded norm independent of $L$. Consequently the error per site tends to zero.

For clarity, the limit exists by tiling a large open square of side $L$ with disjoint open squares of fixed side $m$ and leaving a remainder of area $O(mL)$. Disconnect the tiles and discard the remainder interactions. The energy of the resulting tensor sum is the number of tiles times the tile ground energy. The removed terms have total norm $O(L^2/m+mL)$ by finite range and $\lVert\mathbf S_i\cdot\mathbf S_j\rVert=3/4$. Thus the limsup and liminf of energy per site differ by $O(1/m)$ for every $m$. Sending $m$ to infinity proves existence. Restoring periodic seams costs only $O(L)$. This argument uses no fitted size dependence.

At each size the minimum of the affine expectation values is concave in $g$. For $g\in[i/16,(i+1)/16]$ set $t=16g-i$. In fact the stronger operator statement follows immediately by convexly combining the two endpoint identities with weights $1-t,t$. It gives the bound $(1-t)b_{i/16}+t b_{(i+1)/16}$, and the limit preserves it. The verifier checks the interval partition, both endpoints of each affine function using exact rationals and the nonincreasing slopes. The slope check describes this particular polygon. It is unnecessary for the validity of an individual chord.

## Geometry of reflection cuts

For a disjoint mirror split with the usual spin time reversal on the reflected side, the standard antiferromagnetic square-completion test requires a symmetric positive semidefinite crossing matrix after identifying the halves. In particular a site with zero diagonal entry cannot have a nonzero row. The following calculations concern this test. Frustration alone would not be a proof of failure.

**Actual lattice mirrors.** The two linear mirror types up to point-group conjugation are $F(x,y)=(x+y,-y)$ and $G(x,y)=(-x-y,y)$. A lattice-preserving affine Euclidean reflection adds an integer translation $t$ with $(I+F)t=0$ or $(I+G)t=0$, respectively. In the first case $t=(a,-2a)$, with fixed row $y=-a$. In the second case $t=(a,0)$, with fixed column $2x+y=a$. Thus each mirror contains lattice sites. Neither supplies two disjoint quantum halves of the full lattice.

There are positive submatrices if one removes the fixed sites. Across $y=0$ the only strict cross terms run from $y=1$ to $y=-1$, with displacement $(1,-2)$, giving $gI$ under $F$. This is zero for pure nearest neighbours. Across $u=2x+y=0$ the nearest-neighbour part gives the identity on the first layer and zero elsewhere. For $g>0$ take sites $(0,1)$ and $(1,0)$ on layers one and two. Under $G$ their images are $(-1,1)$ and $(-1,0)$. The crossing principal matrix is
$$
 \begin{pmatrix}1&g\\g&0\end{pmatrix}
$$
with determinant $-g^2$. Even at $g=0$, the positive first-layer submatrix leaves shared quantum spins and their incident bonds. The usual operation of treating the two halves as independent tensor factors does not apply to those spins.

**Forcing a seam between adjacent rows.** The nearest-neighbour crossing graph between $y=0$ and $y=1$ has two staggered edges per site, with coupling matrix $I+T$ up to convention for the cyclic shift $T$. At $g=0$ a positive semidefinite identification would have to choose a positive diagonal everywhere on these rows. The two possible perfect matchings of the cycle give $I+T$ and $I+T^{-1}$, neither symmetric for length at least four. At $g>0$ the second layer on one side couples by a next-nearest edge to the first on the other. Under a depth-preserving pairing its own diagonal is zero since the two second layers are three rows apart. The same obstruction follows from the corresponding two-by-two minor. This is a local seam calculation on the plane or away from any other seam. It rules out these direct disjoint mirror constructions. No impossibility theorem for more general embeddings, positive maps or enlarged auxiliary spaces is needed here.

## How far this support can go

A lower-bound proof consisting solely of translational cancellations on the integer lattice and positive local operators on the twelve images of $C$ transfers to any periodic quotient embedding those images injectively and preserving the physical graph. A Rayleigh quotient on such a finite system gives a **ceiling on the transferable lower bound**. It gives no upper bound on the infinite ground energy by itself.

The separate checker `check_ceilings.py` verifies injectivity and the six physical undirected bonds per original site counted across both shells, then acts on every nonzero amplitude of an integer trial state. The 16-site quotient uses coordinates modulo four. The cyclic quotient of order 21 uses $(x,y)\mapsto x-4y\bmod21$. There is no approximation to a limit in either calculation.

| $g$ | Quotient order | Strict upper bound on any lower certificate transferring to this quotient |
|---|---:|---:|
| $0$ | 21 | $-0.560995738$ |
| $1/8$ | 16 | $-0.534581942$ |
| $3/16$ | 16 | $-0.538274766$ |

Exact fractions are in `CEILINGS.txt`. In particular the stretch target $-0.530$ at $1/8$ is impossible for an inequality covering $L=4$, and also for this transferable proof family even if one states a larger threshold. This does not preclude a different proof restricted to sufficiently large sizes. The cyclic test at zero does not exclude $-0.565$.

## Search and provenance

The proposal and proof have different dependencies. The search used real numerical eigenvectors, sparse cutting planes, proximal updates and smooth minimization. It required no estimate of the infinite energy. Comparisons from preliminary pair-only searches at $g=0$ were roughly $-0.60236$ on 13 sites, $-0.59088$ on the 15-site triangle, $-0.58826$ on the axial rhombus and $-0.57857$ on the centered 19-site hexagon. Those provisional values are diagnostics, with no optimality guarantees. The 19-site test with exchange products restricted to the inner 13 sites made limited progress. A 16-site rhombus allowed many more multi-spin variables at manageable block sizes.

The four-spin stage used all matched products having at least two inequivalent placements of their spatial shape. The six- and eight-spin stages enlarged that set using diameter and total bond-length criteria. For each shape class a fixed orbit sum is imposed. Search directions preserve these sums and the exporter restores them exactly after rounding. Products of disjoint swaps exploit overlap consistency beyond ordinary bond reweighting. The final search used low-lying eigenspaces updated by block inverse iteration and occasional fresh diagonalization, followed by an independent dense eigenvalue screen of the rounded weights. Every proposed shift goes through the exact verifier. A missed eigenvalue or numerical conditioning problem in the search cannot serve as a proof.

The search adapts the exchange-product idea in the read-only ASTRA-07 Kagome star code and the translated-orbit, integer Cholesky and replay methods of the read-only ASTRA-11 square-lattice code. The triangular geometry, many-variable search and certificates here are independent of their data. See `search/README.md` for the source map. No reference engine or external data is needed at replay time.

## Literature and interpretation

This comparison distinguishes model, scale and type of evidence. It is a targeted literature check, not an exhaustive priority determination.

- [Anderson, Phys. Rev. 83, 1260 (1951)](https://journals.aps.org/pr/abstract/10.1103/PhysRev.83.1260) gives the cluster-bound context. An elementary triangle has minimum $-3/4$ from total spin $1/2$. Summing both orientations with a half weight gives $-3/4$ per site at $g=0$.
- [Majumdar and Shastry (1976)](https://physics-legacy.pbsci.ucsc.edu/~sriram/papers/paper_4.pdf) used a seven-site centered hexagon with a two-to-one spoke-to-ring coupling ratio. Their Eq. (9) reports $-0.68634$ per site for the isotropic case, a quoted numerical value. [Van den Broek (1981)](https://www.sciencedirect.com/science/article/abs/pii/0375960181900578) explicitly treats triangular and square nearest-neighbour lattices. [Oguchi, Nishimori and Taguchi (1986)](https://www.jstage.jst.go.jp/article/jpsj1946/55/1/55_1_323/_article/-char/ja) is another triangular-lattice study. I did not verify comparable numerical entries in the latter two papers.
- [Tarrach and Valentí (1990)](https://journals.aps.org/prb/abstract/10.1103/PhysRevB.41.9611) discuss sub-Hamiltonian partitioning. The [Wittmann and Stolze paper located here](https://journals.aps.org/prb/abstract/10.1103/PhysRevB.48.3479) concerns the Emery model. I found no directly comparable triangular benchmark in those records.
- [Hastings on quantum sums of squares](https://arxiv.org/abs/2302.14006), [Kull, Schuch, Dive and Navascués on renormalization relaxations](https://arxiv.org/abs/2212.03014), and [Wang et al. on observable certificates](https://arxiv.org/abs/2310.05844) are relevant methods. [Wang et al. on structured noncommutative optimization](https://arxiv.org/abs/2604.01555) specifically report square lattices up to $16\times16$. I did not identify a stronger, matched triangular inequality from these sources.
- [Ronak Patel's Avon Labs research summary](https://avonlabs.com/papers/triangular-lattice-heisenberg-ground-state-energy/) dated December 9, 2026 reports a strict thermodynamic lower endpoint $-0.584281$ at $g=0$ from an 18-site paired cluster with multi-swap gauges and interval elimination. The page links [Zenodo version DOI 10.5281/zenodo.25027064](https://doi.org/10.5281/zenodo.25027064). I read the research summary and did not independently rerun that release. The increase from this lower endpoint to the tabulated knot here is exactly **0.009772086** per site. Patel also reports a finite-quotient limitation on that paper’s supports, which motivated checking transfer to small quotients here.
- [Weighted seven-site hexagons, aiXiv 2612.07486, Theorem 5](https://aixiv.online/pdf/2612.07486) gives analytic lower bounds $-(7-2\sqrt5)/4$ at zero and $-(39+3\sqrt{141})/128$ at $1/8$, approximately $-0.631966$ and $-0.582992$. The main certificate improves both. The seven-site handoff below is a smaller rational example and makes no novelty claim.
- [Zhu and White](https://doi.org/10.1103/PhysRevB.92.041105), [Hu et al.](https://doi.org/10.1103/PhysRevB.92.140403) and [Iqbal et al.](https://arxiv.org/abs/1601.06018) motivate the intermediate coupling regime. [A recent investigation at $1/8$](https://arxiv.org/abs/2603.08650) discusses competing interpretations. Variational or cylinder estimates are not used to select a rigorous energy floor.

## Independent seven-site handoff

`lean_handoff.json` contains two much smaller full-space proofs. The center has index 0 and the six neighbours have indices 1 through 6 in cyclic order. Use scale $S=100000$, rim numerator $r$ and coupling $g$. Local exchanges are $(S-r)/(2S)$ on spokes, $r/(2S)$ on rim edges and $g/2$ on rim distance-two chords. In every physical nearest direction exactly two spokes and two rim edges contribute, and in each next-nearest direction two chords contribute. Their translated sums are exactly 1 and $g$. The sites embed for $L\ge4$.

| $g$ | $r$ | Per-site lower bound |
|---|---:|---:|
| 0 | 23607 | $-63198/100000$ |
| $1/8$ | 22268 | $-58300/100000$ |

For each case, all 128 computational states are covered in 26 blocks using magnetization, half-turn and reflection. The action for an edge with stored weight $w$ is $w(2P-I)$, and the diagonal shift is $-8$ times the stored bound numerator. This is the local shifted operator multiplied by $8S$. The checker explicitly tests all off-block zeros, full basis orthogonality, the block matrices and the exact factor identities. No representation-theoretic spin reduction is needed for this file.

For a pure-Init Lean implementation, use integers for entries of each lower triangle $L$ and positive denominators $D_j=L_{jj}L_{j-1,j-1}$ with previous pivot 1 initially. Check all pivots positive. With $Q=\prod_j D_j$, one can check $Q M_{ih}=\sum_{j\le\min(i,h)}L_{ij}L_{hj}\prod_{t\ne j}D_t$ purely over integers. This is equivalent to the fraction identity in `verify_handoff.py`. The JSON is a handoff for formalization, with no Lean build or formalization claim.
