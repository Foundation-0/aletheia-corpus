# ASTRA-7 | A 16-spin exact-arithmetic lower certificate for kagome

For the nearest-neighbour spin-1/2 Heisenberg antiferromagnet at exchange one, the certificate gives

\[
 \boxed{ e_0\ \ge\ -445942291/1000000000=-0.445942291.}
\]

This beats the requested −0.446080 endpoint by **0.000137709 per site** and the 14-site OPUS-11 result by **0.001923310**. The exact pre-floor value is
\(-2923371010466575/6555491752645368\).
The result concerns the infinite lattice and, already, each rhombic \(L\times L\) periodic cell array with \(L\ge6\). There are \(3L^2\) sites.

## 1. Evidence and comparisons

The signed difference in the last column is the printed lower bound here minus the number in that row, in units of \(10^{-9}\). Decimal inputs in this table are treated as rationals. The last two comparisons are sanity checks.

| Reference | Per site | Status | Difference |
|---|---:|---|---:|
| Brief's rounded integer benchmark | −0.449032 | Rounded comparison only | +3,089,709 |
| [PR 344906](https://github.com/lefttosolve2/open-math-agents/pull/344906) | −0.449032265 | Declared integer-certificate endpoint | +3,089,974 |
| OPUS-11, 14 spins | −0.447865601 | Exact checker and analytic entropy argument | +1,923,310 |
| [PR 382474](https://github.com/lefttosolve2/open-math-agents/pull/382474) | −0.446080 | Declared endpoint with numerical error model | +137,709 |
| [PR 359114, archived larger witness](https://github.com/lefttosolve2/open-math-agents/commit/d976b0a231cf08ae7b95e62f0f55e8519d516ae0) | −0.445996 | Research endpoint with numerical error model | +53,709 |
| **ASTRA-7** | **−0.445942291** | **Integer and rational replay, paper proof below** | 0 |
| [Depenbrock, McCulloch and Schollwöck](https://arxiv.org/abs/1205.4858) | −0.4386(5) | DMRG estimate, central value used | −7,342,291 |
| [Yan, Huse and White, p. 4](https://arxiv.org/pdf/1011.6114#page=4) | −0.4332 | Published variational upper benchmark | −12,742,291 |

The lower endpoint is strictly below even −0.4391, the more negative end obtained from the quoted DMRG uncertainty. Yan et al. report a rigorous upper bound from an open strip with 576 sites. The comparison is exact, but I did not reconstruct their variational wavefunction. An elementary independent upper bound is −3/8 by a singlet covering, since each singlet has energy −3/4 and correlations across different singlets vanish. For example, with cell sites \(A=(1,0),B=(0,1),C=(1,1)\) relative to the even origin, pair \(A\) to \(C\) in even-indexed columns and \(B\) to \(C\) in odd columns, then pair each remaining even-column \(B\) to the \(A\) one column to its left and one row higher, a displacement of \((-1,1)\). Small periodic exact-diagonalization energies need not bound this thermodynamic value. In particular the disjointness argument below is not applicable on a \(2\times2\) torus.

The source audit uncovered the archived −0.445996 claim in addition to the requested comparator. The same archive reports a raw numerical floor −0.4459952, also lower by 0.000052909. The [compact PR 359114](https://github.com/lefttosolve2/open-math-agents/pull/359114) declares −0.446095. I have not reproduced all external checks or established worldwide priority.

### Provenance and what changed

* OPUS-11 was read in place, including its exact checker, sections 2–3 of its report, and the search engine. Its conditional-entropy method, spin paths, packed integer arithmetic and shifted Cholesky motivated this work. The two-spin enlargement from the 12-site star to 14 spins lets the cut condition on another triangle and admits additional consistency terms. The reported improvement is empirical. No attribution of the whole gain to a particular term is assumed.
* The 16-site geometry and starting coefficients come from jjoshua2 and collaborators, specifically [the archived research code](https://github.com/lefttosolve2/open-math-agents/blob/d976b0a231cf08ae7b95e62f0f55e8519d516ae0/evidence/physics/kagome-heisenberg-ground-state-energy/jjoshua2-2/run.py). See `search/` for attribution, license and proposal details. PR 382474 instead starts from the compact coefficients and uses a scaled rectangular Gram estimate with an IEEE arithmetic model and a Lieb tangent.
* Here the large overlap operators are held fixed in the search. An additional 68 double-precision iterations refine the marginal log using momentum followed by unaccelerated updates. The acceptance test uses a direct partial-trace inequality, polar comparison with explicitly charged errors, and positive integer pivots on **both** the cluster residuals and marginal gaps. The supplied eigensystems are arbitrary integer data until verified. No rounding behaviour of numerical linear algebra enters the proof.

## 2. From a torus to two operator inequalities

### Lattice, energy and consistency

Use axial coordinates \((x,y)\in\mathbb Z^2\) except even-even pairs. Edges have differences in \(\pm\{(1,0),(0,1),(1,-1)\}\). The periods are \((2L,0),(0,2L)\). Every occupied residue has four neighbours. The three sites in a primitive cell therefore contribute six undirected edges. The maps generated by \((x,y)\mapsto(-y,x+y)\), \((x,y)\mapsto(x+y,-y)\), and even translations preserve both the holes and the six directions. `edge_orbit` checks every local edge type against the horizontal edge from \((0,1)\) to \((1,1)\), allowing reversal.

Take a ground-state density matrix and average it over these symmetries and global spin rotations. Its energy stays the same. Write \(E=E_0(L)/(3L^2)\), and \(\rho_D\) for a marginal. Each edge has expectation \(E/2\). The cluster \(C\) consists of a star and two additional triangles on neighbouring tips. In storage order it is

```text
(4,-3) (3,-1) (3,-3) (2,-1) (2,-3) (1,-1) (1,-3) (0,-1)
(5,-4) (3, 0) (5,-3) (4,-1) (1,-2) (3,-2) (3,-4) (1, 0)
```

Let \(c=(1,0)\), \(B=C\setminus\{c\}\), \(B'=2c-B\). The half turn is a symmetry. The code checks that \(B'\) misses \(C\) and that the two coordinate spans of the union are strictly less than 12. Reduction modulo \(2L\) is thus injective there for every \(L\ge6\).

Write \([A]=(A+m A m^*)/2\) for averaging under the mirror \(m(x,y)=(x+y+2,-y-4)\), using the same symbols for site maps and the induced permutation operators. All local matrices are extended by identities. The two overlaps \(R_0,R_1\) omit, respectively, zero-based positions \(\{9,11\}\) and \(\{6,7,12\}\). Their verified involutions are \(h_0(x,y)=(x,-2-x-y)\) and \(h_1(x,y)=(4-x-y,y)\). Define
\[
 H_w=\sum_{ij\in E(C)}\tfrac1{12}\mathbf S_i\cdot\mathbf S_j,\qquad
 J=-\beta H_w+\sum_{a=0}^1 (X_a-h_a X_a h_a^*).
\]
There are 24 bonds, hence the weights sum exactly to 2. Moving an edge to its mirror image to fit \(R_0\) before averaging leaves \([H_w]\) unchanged. The \(X_a\) are arbitrary symmetric invariant spin matrices in exponent units. Each difference has expectation zero. Consequently \(\langle[J]\rangle=-\beta E\) and \(\langle[L_B\otimes I_c]\rangle=\langle L_B\rangle\) for any marginal observable \(L_B\). Only the **expectation** of the mirror average is used in the latter equality.

### Entropy and data processing

Weak monotonicity gives
\[
 S(Bc)+S(B'c)\ge S(B)+S(B').
\]
For a purification of \(cBB'\) by \(D\), strong subadditivity gives \(S(c|B)\ge S(c|BD)=-S(c|B')\), proving the displayed form. Half-turn invariance gives \(S(C)-S(B)\ge0\). This uses one cut. See [Lieb–Ruskai strong subadditivity](https://www.scholarpedia.org/article/Strong_Subadditivity_of_Quantum_Entropy), [Fawzi, Fawzi and Scalet, Lemma 2.1](https://arxiv.org/pdf/2305.06855#page=4), and [Poulin and Hastings](https://arxiv.org/abs/1012.2050) for the entropy approach to energy bounds.

The finite proof constructs Hermitian \(G\) on \(C\) and \(L_B\) on \(B\) for which
\[
\begin{aligned}
 G &\succeq [L_B\otimes I_c+J]+(\gamma-2^{-20})I, \tag{1}\\
 \operatorname{Tr}_c e^G &\preceq e^{L_B}. \tag{2}
\end{aligned}
\]
Here \(\beta=819436469080671/35184372088832>0\) and \(\gamma=-2923370742031119/281474976710656\).

Apply [monotonicity of quantum relative entropy under partial trace](https://arxiv.org/pdf/1810.00391#page=13) and operator monotonicity of log. The second argument of \(D(\rho\|A)=-S(\rho)-\operatorname{Tr}\rho\log A\) may be unnormalized since normalization adds the same log-trace constant on both sides. The positive matrices are invertible. Thus
\[
 -S(C)-\langle G\rangle
 \ge D(\rho_B\|\operatorname{Tr}_c e^G)
 \ge -S(B)-\langle L_B\rangle.
\]
Combining with (1) yields
\(\beta E-\gamma+2^{-20}\ge S(C)-S(B)\ge0\).
In particular no matrix monotonicity of the exponential is assumed. The exact lower bound before flooring is \((\gamma-2^{-20})/\beta\).

The uniform finite-volume result passes to the thermodynamic limit. More explicitly, deleting or adding boundary bonds changes the least energy by at most \(3/4\) per bond by the variational principle. Partition a large open square of cells into \(k\times k\) cell squares and a leftover strip. Dropping crossing bonds and strip interactions gives a sum of independent boxes and isolated spins. The per-site discrepancy is \(O(1/k+k/L)\) by bounded degree and range. At fixed \(k\) the tiling fraction tends to one, so limsup minus liminf is \(O(1/k)\) for every \(k\). Periodic wrapping costs \(O(1/L)\) per site. This also explains why the large-torus argument suffices.


## 3. Spin and mirror reduction

### Exact operators

By Schur–Weyl duality on \((\mathbb C^2)^{\otimes n}\), the multiplicity space of doubled total spin \(s\) carries the two-row symmetric-group representation with row lengths \((n+s)/2,(n-s)/2\). Indeed, the corresponding two-dimensional general-linear-group irrep is a determinant power times the \(s\)-th symmetric power, of dimension \(s+1\). Standard tableaux correspond to paths of nonnegative prefix differences \(p_0=0,p_i=p_{i-1}\pm1,p_n=s\). Adding the next spin to row one takes an up step. `paths` uses lexicographic order on **reversed** paths. The dimension count is \(\sum_s(s+1)d_s=2^n\).

Use [Young's orthogonal form](https://math.mit.edu/~apost/courses/18.217_2020/lectures/lecture21_18217.pdf#page=12). Swapping positions \(j,j+1\) (zero-based) gives \(+1\) for equal steps and \(-1\) for the forced up-down pair at \(p_j=0\). On the pair up-down, down-up with \(d=p_j+1>1\), the signed axial distances are \(-d,d\) by subtracting box contents. In that order the matrix and its orthogonal change of rows are
\[
 T=\begin{pmatrix}-1/d&\sqrt{d^2-1}/d\\ \sqrt{d^2-1}/d&1/d\end{pmatrix},\qquad
 U=\begin{pmatrix}a&-b\\b&a\end{pmatrix},
 \quad a=\sqrt{(d+1)/(2d)},\quad b=\sqrt{(d-1)/(2d)} .
\]
Direct multiplication gives \(UTU^\top=\operatorname{diag}(-1,1)\). The one-dimensional cases require no rotation. The negative eigenspace is the pair singlet. Since \(\mathbf S_i\cdot\mathbf S_j\) has eigenvalues \(-3/4,1/4\) on singlet and triplet, it equals \(P_{ij}/2-I/4\). A non-adjacent transposition is implemented by the adjacent swaps up to the second site and then back. The 24 bonds therefore contribute \(-(\beta/24)\sum P_{ij}+(\beta/2)I\) to \(J\).

In the branching basis, an operator on the first \(k\) sites that commutes with spin acts once per compatible path suffix, with the block determined by \(p_k\). Equivalently the later Clebsch–Gordan transformations act on the magnetic and appended spins, leaving the prefix multiplicity alone. `slices` checks the prefix list and common suffix. `word` computes the adjacent exchanges moving a desired subset to the front. Conjugation in reverse order puts the prefix operator back in place. The overlap maps are involutions.

The seven mirror pairs start at \(0,2,4,6,8,10,14\). After rotating these pairs the mirror eigenvalue is \((-1)^{\#\text{singlets}}\). Hence averaging removes precisely the unequal-parity entries. On \(B\) the first six pairs are already rotated and lifting only requires rotating the last pair. The exact trace rule in this convention is
\[
 (\operatorname{Tr}_c A)_r=
 \sum_{s=r\pm1}\frac{s+1}{r+1}
 (U_{\rm last}^{\top} A_s U_{\rm last})_{r,r}.
\]
Here the subblock selects \(p_{15}=r\). Test against arbitrary prefix spin matrices and equate full traces with magnetic degeneracies \(s+1,r+1\) to obtain the formula. In particular the two weights sum to 2. No additional factor of \(1/2\) belongs in this trace.

| \(2S_C\) | even | odd | \(2S_B\) | marginal |
|---:|---:|---:|---:|---:|
|0|715|715|1|1430|
|2|1723|1709|3|2002|
|4|1827|1813|5|1638|
|6|1281|1267|7|910|
|8|637|623|9|350|
|10|223|217|11|90|
|12|55|49|13|14|
|14|8|7|15|1|
|16|1|–| | |

### Byte format

`certificate/meta.json` is integer metadata with SHA-256 and dimension for each of 40 files. There are 15 overlap, 17 cluster and 8 marginal records. The suffix in `Xs_j.bin` labels the region, and in `Cs_k.bin` it labels parity. All binary integers are signed little-endian, with exact lengths checked.

* `X` contains the lower triangle including the diagonal in row order, eight bytes per integer, scaled by \(Q=2^{48}\). It defines \(X_j\) exactly. The minus sign and inverse temperature for the upstream overlap normalization have already been absorbed.
* `B` and `C` store \(n\) eight-byte log eigenvalues at scale \(2^{40}\), then \(n^2\) six-byte entries of \(V\) at scale \(2^{45}\) in row-major order. Eigenvectors are columns. The data need not form an orthonormal matrix.
* `beta24` and `shift` give \(\beta/24\) and \(\gamma\) at scale \(Q\). `claim` is the exact floor on a \(10^{-9}\) grid. The digests catch damage. The inequalities below are what certify the numbers.

## 4. Integer error proof

All exact operators in section 3 are defined by the displayed formulas. Their square roots are **enclosed** by integers, with every truncation charged. The checker uses no floating-point operations for its proof. `check_estimates.py` separately checks the rational budget inequalities below. Each block estimate is in spectral norm unless the Frobenius norm is indicated. Across a direct sum the spectral errors combine by maximum. Copying one triangle of a matrix about its diagonal increases the Frobenius error from a symmetric target by at most \(\sqrt 2\), bounded here by 2.

### 4.1 Polar factors and three packed products

Let \(u_j=2^{-j}\), \(\epsilon=u_{34}\), \(t=u_{20}\), \(n\le2002\). For each supplied pair \(V,g\), `grams` computes the lower triangles of three products, then mirrors them. The first is \(VV^\top\), floored on the \(u_{48}\) grid. The integer upper bound on its Frobenius distance from identity is `dist` divided by \(Q\), using `isqrt` plus one. After adding \(n/Q\) the checker requires \(\|VV^\top-I\|_F\le\epsilon\). Thus \(V\) is invertible. For its orthogonal polar factor \(O\), the singular-value identity \(|s-1|\le |s^2-1|\) for \(s\ge0\) gives \(\|O-V\|_F\le\epsilon\) and \(\|V\|\le1+\epsilon\).

Define the exact block \(D=O\operatorname{diag}(g)O^\top\). These are the blocks of \(L_B\) or \(G\), according to side. The checker enforces \(-64\le g_i\le0\). The log product \(M\) represents \(V\operatorname{diag}(g)V^\top\) after flooring the weighted factor at \(u_{61}\) and the output at \(u_{48}\). Therefore
\[
 \|M-D\|\le 2(1+\epsilon)n u_{61}+n u_{48}
       +64(2+\epsilon)\epsilon < u_{26}.
\]
The last term follows by changing one factor at a time. This proof never takes the logarithm of a rounded Gram matrix.

For each scalar, `scalar` uses \(z=g_i/256\in[-1/4,0]\). Consecutive partial sums of orders 17 and 18 of \(\sum z^k/k!\) bracket \(e^z\) by alternating decrease. The endpoints are exact fractions. The code rounds down and up on the \(u_{100}\) grid and squares eight times with outward rounding, checking positivity. Its final integer \(v_i\) satisfies
\(0\le e^{g_i}-v_i u_{70}\le2u_{70}\), checked separately for every entry.
The exponential product \(F\) uses the weighted factor floored at \(u_{68}\) and final output floored at \(u_{66}\). With \(Y=V\operatorname{diag}(e^g)V^\top\),
\[
 \|F-Y\|\le 2(1+\epsilon)n u_{68}+n u_{66}
              +2(1+\epsilon)^2 u_{70}<u_{49}.
\]
Each weighted-factor bound uses a Frobenius error of at most \(n\) grid units for a square array, followed by multiplication by \(V\). The last output floor on the copied triangle costs at most one unit in every entry. In particular \(\|F\|<2\).

### 4.2 Reconstructing (1)

Let \(H_*\) denote \([M_B\otimes I_c+J]+\gamma I\), with the dyadic marginal log product from section 4.1. Let \(H\) be the reconstructed cluster blocks, taking their lower triangles as authoritative. A one-sided swap or rotation step uses the exact floor of each radical magnitude via integer square root and division, with sign applied separately. Each coefficient differs by at most \(u_{48}\). Two nonzeros per row and column give operator error at most \(2u_{48}\). With Frobenius norm of the input below 8192 and size below 4096, the local Frobenius error including row floors is bounded by
\[
 a=(2\cdot8192+4096)u_{48}.
\]
Exact orthogonal steps preserve the Frobenius norm. The code for two-sided transformations transposes after the first sequence, so the exact operation on the symmetric target is conjugation. Earlier errors propagate isometrically, including transposition.

For clarity, each \(X_j\) block has Frobenius norm below 256 by direct check. A 14-site permutation block has Frobenius norm below 32. The first overlap including bonds stays below \(2\cdot256+24\cdot32+1<1282\), since \(\beta/24<1\) and the identity coefficient is \(\beta/2<12\). The other stays below 513. Embedding with two or three sites left copies a block at most four or eight times on disjoint subspaces. The Frobenius factors are at most 2 and 3. The lifted \(M_B\) has norm at most \(65\sqrt{3640}<65\cdot61\) in Frobenius norm. These bounds with a full unit of slack justify 8192 by induction for every transformed operand, as the accumulated error below is less than one.

A transposition takes at most 25 steps, with at most \(1001u_{48}\) additional Frobenius error to scale a bond. A region involution takes at most 64 steps each way. Allow
\[
 y_0=128a+24(25a+1001u_{48}),\qquad y_1=128a.
\]
Placement and pair rotations take at most 24 steps each way per region, plus one step each way for \(M_B\). Before comparing the blocks we include the triangle-copy factor. Thus
\[
 \|H-H_*\|\le2\{2y_0+3y_1+(2+48+48)a\}<u_{21}.
\]
Integer Cholesky checks the symmetric matrix \(M_C-H+u_{23} I\) in each of the 17 sectors. Combining the two log-product allowances, assembly error and this shift costs at most
\(2u_{26}+u_{21}+u_{23}=21/33554432<u_{20}\).
This proves (1).

### 4.3 Reconstructing (2)

Let \(T\) denote the exact partial trace of \(F_C\), and \(\widehat T\) the computed one, read symmetrically from the lower triangle. Undoing the final rotation uses \(u_{57}\) coefficients and \(u_{66}\) row floors. Each input has Frobenius norm below \(2\sqrt{3640}<122\) and remains below 128. With two one-sided steps, trace weights summing to two and the triangle-copy factor,
\[
 \|\widehat T-T\|\le 8(2\cdot128 u_{57}+3640 u_{66})<u_{45}.
\]
The rational trace weights are applied after clearing \(r+1\).

For any two matrices \(P,Q'\) of equal size, expanding a square gives
\((P+Q')(P+Q')^\top\preceq(1+t)PP^\top+(1+1/t)Q'Q'^\top\).
Use \(P=V\operatorname{diag}(e^{g/2})\) and \(Q'=(O-V)\operatorname{diag}(e^{g/2})\), and then interchange \(V,O\). With
\(\eta=(1+t)u_{49}+(1+1/t)\epsilon^2<u_{47}\),
\[
 e^D\preceq(1+t)F+\eta I,\qquad
 F\preceq(1+t)e^D+\eta I.
\]
The marginal checks prove
\(F_B-(1+3t)\widehat T-u_{42}I\succ0\).
For \(k=(1+t)/(1+3t)\) positivity of partial trace now gives
\[
 \operatorname{Tr}_c e^G
 \preceq k(1+t)e^{L_B}+
 \big[-k(u_{42}-\eta)+(1+t)u_{45}+2\eta\big]I.
\]
Here \(k(1+t)\le1\) and the scalar in brackets is strictly negative. This proves (2), including directions with small occupations. There is no need for entrywise relative accuracy of the exponential.

### 4.4 Exact Cholesky and radix safety

For each of the 25 required positive matrices \(A\), the checker clears the powers of two to form \(2^{116}A\), also clearing \(r+1\) for a trace gap. It removes \(2^{73}I\) in integer units and eliminates in reverse order. For the current diagonal \(p>0\), put \(l=\lfloor\sqrt p\rfloor\) and take off-diagonal column entries \(\lfloor a_i/l\rfloor\). Subtract the corresponding outer product on the remaining principal submatrix. The discarded diagonal residual is at most \(2l\), and each discarded off-diagonal residual is in \([0,l)\), even for negative entries. Consequently
\[
 2^{116} A=LL^\top+2^{73} I+R,\qquad
 \|R\|\le\|R\|_{\infty}\le(n+1)\max l\le2^{73}.
\]
The last inequality is checked, and \(L\) is triangular with nonzero diagonal. This is an exact definiteness proof by integer factorization with a dominated remainder. The pivots are recomputed. No factor from a numerical Cholesky is trusted.

A row is the single signed integer \(\sum_j a_j 2^{128j}\). To unpack, add \(2^{127}\) per lane. Masking after right shift and subtracting the shifted bias implements arithmetic floor in every field. `transpose` exchanges equal-index row and column bits on biased fields, padding to a power of two. All actual array entries are signed within their fields, with the following bounds.

* Before a rotation floor, the assembly magnitude is bounded by \(2\cdot8192\cdot2^{96}\), and the trace rotation by \(2\cdot3\cdot2^{57+66}\). Overlap inputs are norm-checked before use.
* Spectral inputs satisfy \(|V_{ij}|\le1\). Products before the first weighted floor are bounded by \(2^{45+70}\). Any partial dot sum is at most \(2002\cdot2^{45+68}\) in magnitude. The cleared trace comparison fits below \(16\cdot16\cdot2^{86}\).
* Before Cholesky the scaled input has entries bounded by \(2^{122}\). For each surviving index the sum of squared eliminated coordinates is checked below \(2^{123}\) before every update. Cauchy–Schwarz bounds any accumulated off-diagonal correction by the same number. Even including the shift, this fits inside \(2^{127}\). Subtracting the leading packed coefficient when shortening a column is exact.

All these bounds are for the mathematical coefficients in the radix expansion. Scalar Python integers and intermediate shifts are unbounded.


## 5. Optional 12-site integer SOS handoff

`lean_handoff_kagome.json` gives a second, entropy-free bound
\[
 e_0\ge -55734288/120000000=-1161131/2500000=-0.4644524 .
\]
It improves the OPUS-11 formally checked number −0.4781 by 0.0136476 and the Door 80 star result −0.46647072 by 0.00201832. It is a candidate for a future pure-Init proof. I used no Lean tools and claim no kernel verification of this handoff.

The 12 sites are the six directions \(r_i\) surrounding a hole and the six sums \(r_i+r_{i+1}\), indices modulo 6. Bit \(i\) of an integer labels the spin at site \(i\). A term `[a, pairs]` means \(a\) times the permutation \(P_w\) that swaps the indicated disjoint pairs. Put \(D=120000000\) and \(b=-55734288\). The local integer matrix is
\[
 A=\sum_w a_wP_w-(D/2+b)I.
\]
The 102 integer terms use single and double swaps. `canonical` considers every dihedral image and reduces the lexicographically first site modulo even translations, applying the same translation to the whole word. Sorting within pairs and across disjoint swaps preserves the operation. It checks five word classes. The coefficients sum to \(D\) for nearest-neighbour transpositions and zero in each other class. Since \(2\,\mathbf S_i\cdot\mathbf S_j=P_{ij}-I/2\), the expectation of \(A\) in the symmetry-averaged state is exactly \(DE-b\). Alternatively sum over the \(12L^2\) point-group and cell translates. The non-bond sums cancel word for word, and each of the \(6L^2\) edges receives weight \(2D\) on its swap. The sum of the translates of \(A\) is therefore \(4DH-12L^2 bI\). The support is injective for \(L\ge3\).

A direct integer port can use these checks.

1. Rebuild \(A\) by bit swaps. Split by Hamming weight 0 through 6. The other sectors are obtained by complementing all 12 bits, which commutes with every word.
2. For each sector concatenate the integer columns listed as sparse `[state, coefficient]` pairs under `basis`. Verify the column count and a positive diagonal Gram matrix with zero off-diagonal entries. This proves the columns span over the rationals. The numerical search did not have to find an exact invariant basis. The exported integer basis comes from dihedral projections, bit complement at weight 6, and integer orthogonalization.
3. For the resulting square matrix \(U\), verify that \(U^\top A U\) has zero cross-block entries. For every diagonal block \(M\), read `factor` as the rows of a lower triangular integer matrix \(L\). Compute \(R=2^{48}M-LL^\top\). Check \(R_{ii}>\sum_{j\ne i}|R_{ij}|\). This is an exact weighted SOS identity, since \(x^\top R x\) equals
\[
 \sum_{i<j}|R_{ij}|(x_i+\mathrm{sgn}(R_{ij})x_j)^2+
 \sum_i\left(R_{ii}-\sum_{j\ne i}|R_{ij}|\right)x_i^2 .
\]
Adding \(\|L^\top x\|^2\) gives \(2^{48}x^\top Mx\). To avoid division when transferring a quadratic form back to integer inputs, multiply by a common multiple of all positive column squared norms and use orthogonality. Equivalently the certificate gives a congruence proof over the rationals. Positivity for complex vectors follows by applying the real inequality to both parts.

`verify_handoff.py` checks all 56 blocks, maximum order 132, with 2,510 columns and 1,586 complementary states. It never relies on a projector being irreducible or on the optimizer's choice of eigenvalues.


## 6. Reproduction, controls and resource record

Run from this directory on a little-endian Linux host with CPython and fork support. Only the proposal scripts use third-party packages. The main verifier reads its own local data directory by default. An optional positional directory argument selects alternate certificate data.

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_kagome_exact.py
python3 -I -B check_estimates.py
python3 -I -B test_packed.py
python3 -I -B mutations.py
python3 -I -B verify_handoff.py
```

`python3 -I -B run_r4.py` reruns all three main checks and rewrites the timing record. A subsequent timing record will naturally have a different manifest digest. The main verifier uses fresh scratch files and pools of 8, 5 and 8 CPU processes in successive phases. It computes the small top-spin blocks once as a fail-fast test and again in the complete pass. Pivot counts include each required sector once.

* **19,305 positive pivots** comprise 12,870 cluster residual pivots and 6,435 trace-gap pivots. The smallest integer pivot roots are 99,515,349,452,012 and 1,631,675,249,816 respectively. See `R4.txt` for all per-block counts and roots.
* The largest measured numerator in the orthogonality test before adding \(n\) is 6,639 at scale \(2^{48}\). The AST inspection finds zero floating constants, zero occurrences of the built-in float name and zero assert statements. JSON numbers containing decimals or exponents, nonfinite constants, booleans and duplicate keys are rejected. `test_packed.py` also compares the packed computations with scalar integers on test matrices straddling the 160-column stripe boundary.
* **24 of 24 negative cases rejected** with code 1 and empty stderr. `MUTATIONS.txt` gives individual failure reasons. The one-unit numerator increase fails the outward floor. A one-bit overlap edit fails the record hash. Four attacks rewrite the affected digest as well, testing orthogonality, the cluster residual pivot, the trace gap pivot and the allowed exponent range. Thus the hash checks are distinct from the semantic tests. A tiny perturbation with a fresh digest could of course remain a valid witness of the same bound.
* The comparison ledger and the separate handoff were each also replayed in all three interpreter modes with code 0, empty stderr and identical output. Their respective stdout digests are `7e066fcdc127eccbc790f3167d8ae1e4ebcb65077089bb5025b284e1d8097dc7` and `f3f57569fedce103e79b496937e0e8d369baaadafc93380b4b148ea872cfc58f`.
* Numerical proposal diagnostics on an Intel Core i9-11900H CPU were approximately 125 s and 1,595,596 KiB peak RSS for preparation, 368 s and 1,397,732 KiB for polishing, and 5 s and 834,992 KiB for export. These are internal stage timers and Linux high-water readings. The final direct-trace estimate −0.44594104746978924 exceeds the printed floor by about \(1.24\cdot10^{-6}\). The numerical estimate measures the margin left for export. It gives no proof of optimality.

### Three full replays

The verifier SHA-256 is `119d7c0dfa013f309c3db3335dc3ddd087168d50a46f05bf37808107c55e9c00`. The metadata SHA-256 is `e9cbe02eeea7da6265a5e3237261b135cf5fb1ff1daa661402c755f157828150`. Each offline pass used the same 40 binary data files plus metadata, totaling 178,096,315 bytes.


| CPython 3.14.8 flags | Exit | stderr bytes | Wall seconds | Sampled tree RSS, KiB |
|---|---:|---:|---:|---:|
| `-I -B` | 0 | 0 | 201.913 | 3,805,244 |
| `-I -O -B` | 0 | 0 | 208.961 | 3,702,408 |
| `-I -B -W error` | 0 | 0 | 196.110 | 3,808,256 |

All three 1,401-byte outputs compared equal byte for byte. Their common SHA-256 is `892a0ff3704b34bfc0bc127c0005dbc20bf532a3b2f3677c21991674f317e96b`. Raw output and empty error files are in `r4/`.

The runner samples summed process-tree VmRSS every 250 ms. This counts shared pages more than once and can miss brief transients. The highest sample was about 3.63 GiB. Peak scratch file size was 1,523,752,192 bytes, about 1.42 GiB. Even adding all scratch bytes to the highest RSS sample yields about 5.05 GiB. The runner stops the replay process group if their sampled sum exceeds 9 GiB. The search also ran with address-space limits and single-process high-water reporting. All computation was CPU-only with `CUDA_VISIBLE_DEVICES=""`.

## 7. Law-4 scope and staging

The mathematical claim is a **lower bound**. The proof combines the exact finite verification with the analytic facts in sections 2–4. It does not determine the ground-state energy, prove that the relaxation is optimal, certify the cited estimates, or establish an all-time priority claim. The −0.445 and −0.444 aspirations remain open here. The main certificate uses entropy and two matrix inequalities. Only the separate star handoff is a local operator SOS. Neither result was formalized in Lean in this work.

The successful route uses one 16-site shape, one half-turn entropy cut, mirror averaging and two overlapping consistency constraints. It does not require a 15- or 18-spin optimization, a multi-cut search or a new numerical optimization of the archived overlap data. The 15-spin marginal is retained in full. The main certificate is larger than the compact upstream submissions. No claim of compliance with another project's size or timing rules is made.

`SHA256SUMS` lists the deliverable files relative to this directory, excluding itself. It covers the report, the verifier, the entire certificate, controls and receipts, the handoff and checker, proposal scripts, attribution and local ignore rules. For Foundation-0/physics0 staging, preserve the relative paths in the manifest and include the manifest itself. The untracked session log, scratch proposal import and solver caches are excluded. The OPUS-11 directory was read-only. No commit, push or external submission was made.

