# ASTRA-11 · Exact lower bounds for the square-lattice spin-1/2 model

## Scope and results

Put \(g=J_2/J_1\), \(J_1=1\), and \(S^a=\sigma^a/2\). Each undirected bond occurs once. All the following bounds are per spin and use the same normalization. The statements concern energies only. No assumption on the phase, ordering, gap or ground-state uniqueness enters.

| \(g\) | Rational lower bound | Exact decimal | Certificate |
|---|---:|---:|---|
| 0 | \(-678873/1000000\) | −0.678873 | 18-spin half |
| 2/5 | \(-2119/4000\) | −0.529750 | 18-spin half |
| 1/2 | \(-100763/200000\) | **−0.503815** | 18-spin half |
| 3/5 | \(-264036586999/500000000000\) | −0.528073173998 | translated 16-spin cluster plus a fraction of the half-point model |

**Applies to every periodic square of integer side \(L\ge6\), including odd sides, and to the thermodynamic limit.** There is no finite-size extrapolation. The direct cluster and the reflection comparison play different roles below. This is an arithmetic certificate with a written mathematical proof. The analytic transfer inequality and the representation theory are explained here for review. No Lean verification is claimed.

### Comparisons and limits of the claim

The read-only Strike 03 report gives \(-10451/20000\) and \(-4307/6250\) at the frustrated midpoint and at zero. The respective improvements are 0.018735 and 0.010247. The midpoint also exceeds −0.510813 by 0.006998 and the −0.506 target by 0.002185. The 2/5 point exceeds −0.534018. The latter two SDP comparisons at 1/2 and 2/5 come from [Wang et al., Table 12](https://arxiv.org/pdf/2604.01555#page=36) and concern a numerical calculation at side 10. The 3/5 result is weaker than that table's −0.505984. A higher bulk lower bound does not imply a higher optimum of their particular SDP.

The 6×6 values near −0.529745 and −0.503810 were already known numerically [Wang et al., Table XI](https://arxiv.org/pdf/2310.05844#page=21). For the unfrustrated numerical value near −0.678872 see [Table 1 in Chinese Physics B 31, 080203](https://cpb.iphy.ac.cn/fileCPB/journal/article/cpb/html/2022/1674-1056/cpb_31_8_080203.shtml). The new calculation certifies one-sided rational statements without trusting those final digits. Theorem 1.1 of the [square-lattice preprint by R. Patel](https://avonlabs.com/papers/square-lattice-heisenberg-energy-bound/square-lattice-heisenberg-energy-bound.pdf) gives −0.678874405. The difference is 0.000001405 in our favor. I checked the stated value in the December 2026 PDF, without replaying its separate verification archive. I make **no unconditional worldwide priority claim**. A search and a comparison with these baselines cannot establish the absence of other exact results.

The stretch targets −0.503 and −0.678 are missed. Section 5 gives an arithmetic obstruction to reaching them via this exact 6×6 comparison alone. That obstruction places no ceiling on the bulk energy or on other proof methods.

## 1. Translation identity, transfer to every side, and the limit

Write \(B_{uv}=\mathbf S_u\cdot\mathbf S_v\), \(a=(1,0), b=(0,1)\). At the origin take
\[
 P_g=\tfrac12(B_{0a}+B_{b,a+b}+B_{0b}+B_{a,a+b})
           +g(B_{0,a+b}+B_{b,a}).
\]
Then, identically on the torus,
\[
 H_L(g)=\sum_{x\in(\mathbb Z/L\mathbb Z)^2}\tau_x P_g .
\]
For a fixed displacement and a chosen starting site there is exactly one translate of each oriented edge with that start. Horizontal and vertical bonds get two halves each. Each diagonal gets one copy. The four displacements \(a,b,a+b,a-b\) are distinct modulo reversal and none equals its negative for the stated sides. The verifier checks this stencil, the actual 6×6 coupling table and the two reflected seams. The comparison that follows is essential. The periodic seams of a small torus cannot simply be counted as unit bonds of a translated patch.

### A finite-dimensional transfer argument including odd circumferences

Fix a transverse period \(h\ge 6\). Each column has its internal ring Hamiltonian \(h_0\). For \(0\le g\le 1/2\), the intercolumn exchange is the sum over rows of
\[
 (1-2g)\mathbf S_y\cdot\mathbf S'_y+
 g(\mathbf S_y+\mathbf S_{y+1})\cdot(\mathbf S'_y+\mathbf S'_{y+1}).
\]
Thus the coupling equals \(\sum_\nu A_\nu\otimes A_\nu\), with Hermitian single-column operators odd under spin time reversal, absorbing square roots of nonnegative weights. This is the square-lattice reflection structure used by [Zhang and Paul](https://arxiv.org/abs/2612.29534). The following elementary discretization avoids assumptions on an infinite-dimensional trace kernel or on divisibility of the width.

At inverse temperature \(\beta>0\), choose \(N\) slices and \(d=\beta/N\). Give each interface at each slice a label 0 or \(\nu\). Set \(A_0=I\) and \(q_0=1,\ q_\nu=\mathrm i\sqrt d\). For the two adjacent labels \(s,t\) put on the column
\[
 C(s,t)=(I-dh_0)\, q_s q_t\, (A_s A_t+A_t A_s)/2 .
\]
This local matrix is symmetric in its labels. Summing the tensor product of the columns over the cyclic interface labels gives a one-slice operator \(I-dH_{m,h}+O(d^2)\). A sole nonzero label contributes exactly the desired leading \(-d A_\nu\otimes A_\nu\). Each extra label adds a full power of \(d\). The error estimate is in operator norm for each fixed finite rectangle because the sum is finite. Consequently the trace of its \(N\)-th power tends to \(Z_{m,h}\).

Now group by columns. The finite matrix \(W_N\) on strings of \(N\) labels has entry \(\operatorname{tr}\prod_j C(s_j,t_j)\), with a common ordered product. It is symmetric and **real**. The antiunitary spin time reversal on the column fixes \(h_0\), sends every nontrivial \(A_\nu\) to its negative and conjugates \(\mathrm i\). Each \(q_s A_s\) is invariant. Conjugation of a trace by an antiunitary gives its complex conjugate. This proves reality without rotating alternating columns on an odd cycle. The discretized partition function is exactly \(\operatorname{Tr} W_N^m\). For each integer \(m\ge6\), its eigenvalues give
\[
 |\operatorname{Tr} W_N^m|\le\sum_j|w_j|^m
 \le (\sum_j |w_j|^6)^{m/6}=(\operatorname{Tr} W_N^6)^{m/6}.
\]
The last inequality follows by dividing the sixth powers by their sum. Pass to \(N\to\infty\), then to \(\beta\to\infty\) using \(-\log Z/\beta\to E_0\). Repeat along the other axis. Hence
\[
 E_0(L,L;g)/L^2\ \ge\ E_0(6,L;g)/(6L)\ \ge\ E_0(6,6;g)/36 .
\]
This step uses no commutation of spin insertions. At \(g=1/2\) the zero coefficient is allowed. At \(3/5\) the displayed positive factorization fails, and we use Section 6.

For completeness, a bounded finite-range spin interaction has the same limiting ground energy density with open and periodic boundaries. Cutting or adding bonds changes the lowest eigenvalue by at most the sum of their norms, at most \(3/4\) times the sum of the absolute weights. Tile a large open square by disjoint side-\(k\) squares plus a remainder. The seams cost \(O(L^2/k)\), and discarding the remaining sites and their bonds costs \(O(kL)\). The ground energy on disjoint tiles is additive. First send \(L\) to infinity at fixed \(k\), then \(k\) to infinity. The limsup and liminf differ by at most \(O(1/k)\) for every \(k\), and closing the outer seam costs only \(O(L)\). This also gives the usual infinite-volume variational energy density by restricting states to boxes and by taking translation averages of products of open-box ground states.

## 2. Cone certificate on a half of the auxiliary square

Cut between columns 2,3 and 5,0, numbering from 0. Reflect the right half by \(x\mapsto5-x\). Use the time-reversed basis on that half and identify a state with its coefficient matrix \(X\). A reflected spin acts by right multiplication by \(-S^a\), since the basis gives \(-\overline{S^a}\) before transposition. With \(h\) the internal Hamiltonian on three periodic six-spin rings,
\[
 \mathcal H(X)=hX+Xh-
 \sum_{x\in\{0,2\}}\sum_{y,z,a}K_{yz}S^a_{x,y}X S^a_{x,z},
 \qquad K=I+g(T+T^{-1})
\]
where \(T\) is the cyclic shift. The half has 30 nearest and 24 diagonal edges. The two seams together have 12 nearest and 24 diagonal edges. These give 72 of each in total. The crossing term is a completely positive map \(\Phi\) with a minus sign.

The Hilbert-Schmidt self-adjoint operator \(\mathcal H\) commutes with taking adjoints. From any lowest eigenmatrix take a nonzero Hermitian part, using the imaginary part if necessary. Replacing it by its spectral absolute value preserves the squared norm and the two \(h\) contributions. For a Hermitian Kraus operator \(A\) the subtracted trace is \(\sum_{ij}x_i x_j |A_{ij}|^2\) in its eigenmatrix basis. Replacing the eigenvalues by their absolute values cannot decrease that sum. Thus a nonzero ground matrix \(X\succeq0\) exists. For a witness \(W\succ0\) and \(R=(\mathcal H-\lambda)W\succ0\),
\[
 (E_0-\lambda)\operatorname{tr}(XW)=\operatorname{tr}(XR)>0.
\]
This proves the bound without having to assume that any specific spin or momentum sector contains the ground state. Here \(\lambda=36b_g\), where \(b_g\) is the rational in the table.

## 3. Reconstructing the 18-spin matrices

The implementation is in `angular.py`. It couples the two boundary rings first, resolves their interchange, then adds the center ring. The symmetries are spin SU(2), the dihedral symmetries of the transverse hexagon \(D_6\cong S_3\times C_2\), and the boundary-ring exchange. Integers \(j\) are physical spins. The spatial labels −1, −2, −3 denote the trivial, sign and two-dimensional standard representations of \(S_3\), respectively. Parities \(p,e\) denote translation by three and boundary-ring exchange. Each sector \(i=(j,d,p,e)\) has carrier dimension \(d_i=(2j+1)\dim d\) and multiplicity \(n_i\). The witness acts as \(W_i\) on the multiplicity and the identity on the carrier. The 105 sectors satisfy
\[
 \sum_i d_i n_i=262144,\quad \sum_i n_i=32420,\quad
 \max n_i=1130,\quad \sum_i n_i^2=19927068.
\]
The verifier counts every magnetization via \(\sum_{j\ge |m|}n_i\dim d=\binom{18}{9+m}\). In weight zero, a spin rotation by \(\pi\) about \(y\) has eigenvalue \((-1)^j\), and differs from bit flip by \((-1)^9\). The checker counts both flip signs separately.

### Integer carrier bases

Use divided lowering powers from a highest weight. Component \(r\) of spin \(j\) has relative squared norm \(w_j(r)=\binom{2j}r\). The standard spatial representation has relative weights \((1,3)\). For a reflection-even vector \(u\), take \(v=(R-R^2)u\), with \(R:y\mapsto y+2\). Then \(2Ru=-u+v\), \(2Rv=-3u-v\). On one ring, project bit states by translation parity, reflection and the trivial or standard rotation projector. Integer orthogonalization against already constructed vectors removes the other copies and all lowered higher spins. The code checks highest weights, norms, generators and orthogonality in every weight space. Each of the 64 states is accounted for.

The tables `cg(a,b,c)` are unnormalized columns \(C_{ab}^c(r,s;t)\) with squared norm \(N w_c(t)\). In orthonormal coordinates write
\[
 U_{ab}^c(r,s;t)=C_{ab}^c(r,s;t)
       \sqrt{w_a(r)w_b(s)/(Nw_c(t))}.
\]
The code checks both ladder actions, or the two spatial generators, and all pairwise orthogonality, swap phases and completeness. The spin swap phase is \((-1)^{a+b-c}\). For the spatial group the only negative swap phase in these conventions is the sign inside standard times standard. For different outer-ring labels take symmetric and antisymmetric combinations with the product swap phase, divided by \(\sqrt2\). For identical labels keep only the allowed phase. These orthogonal pair and triple products reconstruct a whole basis, including the partners of nontrivial representations. Stored labels, multiplicities and fingerprints are compared with the reconstruction.

### Channel normalization and contractions

Use real spatial vectors \(p^y\) or \(p^y\) times the period-three patterns \((2,-1,-1),(0,-3,3)\), divided by their lengths. The checker verifies that the resulting six orthonormal modes have eigenvalues
\[
 f=(1+2g,\ 1-2g,\ 1-g,\ 1+g)
\]
in the order trivial-even, trivial-odd, standard-even, standard-odd. Each standard entry has two components. For a unit spatial vector take its weighted spin components in spherical order \((-S^+/\sqrt2,S^z,S^-/\sqrt2)\). Thus the scalar product uses the reversed spin index with signs \((-,+,-)\) and the CP sum uses the adjoint. In the integer divided-power basis the three raw actions are \((-S^+,2S^z,S^-)\). The code tests **all** ring matrix elements against the reduced form, including forbidden zeros.

In normalized coordinates a reduced coefficient \(t_{ab}^k\) means the matrix element with output carrier \(\alpha\), input \(\beta\) and operator component \(\mu\) is \(t_{ab}^k U_{kb}^a(\mu,\beta;\alpha)\). Here spin and spatial coefficients multiply. Each irreducible product is multiplicity-free at one coupling. This fact also follows from the complete tables and their distinct highest weights and spatial types.

For clarity, the recoupling implemented by `rec` contracts \(U_{ac}^{i}\), \(U_{bc}^{l}\), \(U_{kb}^{a}\) over the common carrier indices, projecting a tensor on the first factor. The result equals a scalar times \(U_{kl}^{i}\). Evaluate it at a nonzero entry for highest output and divide by that entry. In `scalar`, contract \(U_{ac}^{i},U_{bd}^{i},U_{kb}^{a},U_{kd}^{c}\) at the same highest output and input, pairing the two channel indices by the scalar-product metric above. Substitution of the weights in the displayed formula for \(U\) leaves a single radical times an integer ratio in either calculation. This is why the code needs only integer square roots.

Let \(A,B\) be the two outer-ring tensors for a mode. A pair transition from parity \(e'\) to \(e\) selects \(A+ee' B\), with matrix element twice that of \(A\). The intrahalf exchange to the central ring uses the even sum. The two distinct seams use
\[
 A W A^*+B W B^* =
 \tfrac12\sum_{s=\pm1}(A+sB) W (A+sB)^*.
\]
Using column orthonormality of \(U\) to sum the input and operator components gives the reduced residual
\[
 R_i=h_iW_i+W_i h_i-\lambda W_i-
 \tfrac12\sum_{k,l} f_k T_{il}^k W_l(T_{il}^k)^t .
\]
Each \(T\) is the reduced pair tensor lifted past the spectator center ring. There is no further carrier dimension multiplier in this formula. Trace computations do use \(d_i\). These conventions fix both the factor of two and the spin normalization.

## 4. Integer certificate and rigorous enclosures

No solver value or machine arithmetic tolerance is an input to acceptance. The multiplicity-space witnesses themselves are rational. Their representations in a normalized spin basis involve square roots. The checker uses exact integer enclosures for those radicals and explicitly spends a rational error allowance. This distinction matters when interpreting “exact arithmetic.”

### Positive integer factors

For each of the three 18-spin calculations each binary file contains the columns of an upper triangular integer matrix \(U\), in increasing order, column \(j\) containing entries 0 through \(j\) as signed little-endian 64-bit integers. Set
\[
 W_i=2^{-68}U_i U_i^t .
\]
This is ordinary lower Cholesky after reversing the order of coordinates and columns. The verifier requires every diagonal root strictly positive, reconstructs the exact integer product by a sum of column outer products, checks the trace against the sum of all squared entries, and matches a SHA-256 commitment to its entire lower triangle. The operator calculation uses this freshly computed product. Even a forged commitment cannot replace the Gram computation or the cone test. There are 32,420 positive pivots per point. The largest allowed trace of any \(W_i\) is \(2^{22}\), hence also an operator-norm bound.

### Enclosures of the reduced Hamiltonian

The following bounds explain the shift and width constants in `angular.py`, `exact_core.py` and `verify_j1j2_exact.py`. Define \(Q=2^{96}\). For a radical \(x\sqrt{n/d}\) the integer
\(\operatorname{sgn}(x)\operatorname{isqrt}(\lfloor x^2Q^2 n/d\rfloor)\)
has absolute error less than one in units of \(1/Q\). All input coefficients to this operation are integers. Each subsequent fixed-point product floor adds less than one such unit. A convenient conservative bound for the pre-rounding errors of entries of \(h_i,T_{il}^k\) is \(2^{24}/Q\). Here are details to audit that bound.

* A normalized one-ring component has norm at most \(\sqrt{6/2}=\sqrt3\), by Cauchy-Schwarz on its six spatial coefficients and \(\|S^\pm/\sqrt2\|\le 1/\sqrt2\). Combining at most six spin and spatial components as a horizontal block row gives norm at most \(\sqrt{18}<5\). The reduced matrix is a restriction to isometric carriers, so the same bound holds. For two outer rings the corresponding bound is \(2\sqrt{18}<9\). A ring Hamiltonian has norm at most \(6(3/4)<5\).
* The first-factor recoupling contracts two isometries and an adjoint isometry, so each normalized scalar has modulus at most 1. The two scalar-product recouplings have absolute values at most 3 for spin and 2 for space, summing over orthonormal components. The first-factor product `prolong` has error at most \(4/Q\). Each outer-pair matrix entry adds at most four products of two projection amplitudes, twice a ring coefficient and, for tensors, one recoupling product. Telescoping product differences, using projection amplitudes at most 1, gives error below \(2^{10}/Q\) before deletion of values of absolute size at most \(1024/Q\). Thus even allowing for deletion the error is below \(2^{12}/Q\). The deletion occurs only on the outer pair tensor.
* In the last lift multiply once more by a recoupling product. In the central exchange term, at fixed row, column and mode the outer and central indices are fixed. There is one product of the pair coefficient, one ring coefficient and the two scalar recouplings. Bounding their magnitudes by 10, 6, 4 and 3, respectively, bounds its error by \((6\cdot4\cdot3\cdot2^{12}+10\cdot4\cdot3+10\cdot6\cdot3+10\cdot6\cdot4+1)/Q\). There are at most four such terms with weights at most 2, plus the pair and central Hamiltonians. This fits the stated \(2^{24}/Q\) bound. The sum divided by ten in the final rounding adds at most one more \(1/Q\) unit and is harmless in the next bound.

Round these matrices to multiples of \(2^{-46}\). Including the previous errors gives an entrywise error below \(2^{-46}\). Each dimension is below \(2^{11}\), so each operator error is at most \(\delta=2^{-35}\) by the Frobenius norm. Likewise \(\lambda\) is floored with error below \(2^{-46}\). The checker floors \(W_i\) and the first product \(T W_l\) to multiples of \(2^{-30}\), each floor operation incurring at most \(\eta=2^{-19}\) in operator norm. In the second product it uses the transpose of that floored first product. The error bound applies to the transpose as well.

Let \(w=2^{22}\). The internal Hamiltonian has norm at most \(32\), from the sum of its bond norms, and \(|\lambda|<25\). By the triangle and product inequalities the total operator error in the implemented residual is bounded by
\[
 (2\delta+2^{-46})w+(2\cdot33+26)\eta
 +48\left[19\delta w+10^2\eta+10\eta\right]<1/4.
\]
Indeed the tensor norm is at most 9, and at most 10 after rounding. The coefficient \(f_k/2\) never exceeds 1. For fixed output there are at most three input spins, two exchange signs, two parities, and at most \(1+3\) spatial channels including all input representations, for a total of at most 48. The program checks the count and the displayed strict inequality in rational arithmetic. It tests the entire computed matrix \(\widehat R_i-I\) by summing **all** squared residual entries and using an upward integer square root. The requirement \(\|\widehat R_i-I\|_F<3/4\) leaves \(\|R_i-I\|<1\) in operator norm. This remains valid for asymmetric intermediate floors. Thus every exact \(R_i\) is positive definite.

### Signed packed arithmetic

A row is an integer polynomial evaluated at \(B=2^{112}\). Packing uses a bias of \(B/2\) in each lane and subtracts the whole bias after concatenation. The lower-triangle Gram hash uses the biased 14-byte little-endian lanes in row order. Addition and scalar multiplication are integer polynomial identities. Only at extraction, floor, transpose and prefix operations does the signed range need to hold. Prefix masks apply to individually biased column entries. Transpose permutes the row and column address bits on biased lanes with zero padding. The downshift removes the low bits in every lane and subtracts the reduced bias.

Gram entries are bounded by their trace, at most \(2^{90}\) before dividing by \(2^{68}\), or \(2^{110}\) in the local check. The local target entries are below \(2^{40+64}\) in magnitude. The rounded products \(hW\) and \(TW\) are bounded by \(33(w+1)\) and \(10(w+1)\) before scaling by \(2^{76}\). For the final extraction, the unreduced CP term is bounded by \(18w\), since the sum of the two seams' absolute bond weights is at most 24 and each of the three spin products contributes at most \(1/4\) times \(w\). The true residual is thus bounded by \((2\cdot32+25+18)w\). Allowing for subtraction of the identity and all rounding errors still gives a value below \(2^{111}\) after multiplying by \(20\cdot2^{76}\), as checked. This argument permits cancellation before the last unpack. The bits of a packed intermediate are never interpreted as independent lanes without a range bound.

## 5. An upper bound on what the auxiliary comparison can deliver

The same verified matrices yield a Rayleigh trial vector on the **auxiliary 6×6 torus**. Since \(0\prec R\prec2I\),
\[
 \frac{E_0(6,6;g)}{36}\le
 b_g+\frac{\operatorname{tr}(WR)}{36\operatorname{tr}(W^2)}
 < b_g+\frac{2\sum_i d_i\operatorname{tr}W_i}
 {36\sum_i d_i\sum_a (W_i)_{aa}^2}.
\]
The verifier computes this last rational from the integer Gram diagonals and checks it is below −0.503 at the midpoint and below −0.678 at zero. No such upper bound transfers in the direction of Section 1. This explains why further tightening the shifts on this same auxiliary square cannot meet those two stretch targets.

## 6. The 3/5 endpoint by an optimized open cluster

For this endpoint take the open \(4\times4\) square, with all 120 pairs allowed. Group them first by sorted absolute displacement and then into \(D_4\) orbits. There are 21 orbits. The exact list is generated in `verify_handoff.geom(16)`. If \(a_r\) is the integer at index \(r\) of `local.coeff` in the metadata, each edge in that orbit gets \(2a_r/(D|r|)\), with \(D=10^7\). Call the resulting Hamiltonian \(C\). Set
\[
 s=9259308/D,\qquad c=-4907560/D .
\]
Let \(\overline C\) average the cluster with its quarter turn. This average also works for the rectangular handoff. The integer displacement totals after averaging, in units of \(1/(8D)\), are \(8Ds\) for each axis and \(4Ds+8D/10\) for each diagonal. Every other displacement has total zero. The checker sums each oriented edge in each placement modulo simultaneous reversal. All placements inject for \(L\ge6\). Even if distinct long displacements coincide after reduction modulo \(L\), reducing the already-zero sums leaves zero. The exact identity is
\[
 H_L(3/5)=(1-s)H_L(1/2)+\sum_x\tau_x\overline C .
\]
In particular the diagonal coupling is \((1-s)/2+s/2+1/10=3/5\), and the axial coupling is \(1-s+s=1\). The required claim is \((1-s)b_{1/2}+c\). No positivity assumption on the 3/5 seam is made.

### The integer SOS for \(C-cI\)

Rotational invariance in spin means each eigenvalue occurs in the weight-zero space. For 16 half-spins all irreducible spins are integers, each containing weight zero. Equivalently the ladder operators take a nonzero-weight eigenvector towards zero with nonzero norm by the standard angular momentum identity. The checker uses the 12,870 weight-zero bit strings. It projects by both axis reflections and spin flip, and also by the coordinate interchange for equal axis signs. For unequal axis signs the interchanged sector is an equivalent partner. The code explicitly includes that partner in its orthogonality and completeness test. Every basis vector is a signed orbit sum with squared norm equal to the orbit size. Thus this is a congruence reduction, with the energy shift multiplied by the basis norm.

The ten distinct blocks have dimensions 887, 844, 787, 752, 1568, 1632, 800, 768, 836, 796. Their dimensions sum to 9,670. The two unequal-axis partners add 3,200. The integers in each target matrix \(M\) are the entries of the congruence of \(16D(C-cI)\). In the bit basis, \(4B_{ij}\) has diagonal \(+1\) on equal bits and \(-1\) on unequal bits, with swap amplitude 2 in the latter case. Acting at one orbit representative and multiplying by orbit size gives the entries since the couplings commute with the signed group. Both triangles are checked for symmetry.

The local files store upper integer factors in the same order as Section 4. Here the verifier forms the exact difference \(E=2^{64}M-UU^t\) and checks \(E_{ii}>\sum_{j\ne i}|E_{ij}|\) at every index. This is an exact SOS, including the remainder. For each nonzero \(E_{ij}\) with \(i<j\), use the column \(e_i+\operatorname{sgn}(E_{ij})e_j\) with coefficient \(|E_{ij}|\). Add the residual positive diagonal with columns \(e_i\). Equivalently multiply each such column by its positive integer coefficient and put that coefficient in the denominator diagonal. Together with the triangular columns (denominator 1), this is an exact integer rectangular \(L D^{-1}L^t\) for \(2^{64}M\). The remainder is fully determined by the input and factor. All leading triangular roots must also be positive.

## 7. Continuous envelope

For a fixed size and \(a\le g\le b\), the two nonnegative weights \((b-g)/(b-a)\), \((g-a)/(b-a)\) sum to one. The Hamiltonian is their combination of the endpoint Hamiltonians. Applying both endpoint lower bounds to the same state and taking the infimum proves the chord inequality. The limit preserves it. The checked envelope on the requested interval is
\[
 e(g)\ge\begin{cases}
 (5187/20000)g-63349/100000, &2/5\le g\le1/2,\\
 -(12129086999/50000000000)g-38252413001/100000000000,&1/2\le g\le3/5.
 \end{cases}
\]
The checker additionally includes the segment from zero to 2/5, \((149123/400000)g-678873/1000000\). It checks endpoints, intercepts, slopes and their order using fractions. The whole construction is pointwise in \(L\).

## 8. Search, handoff and verification procedure

### How the candidates were found

Strike 03 used this type of cone test on a 12-spin half and left the 18-spin case open. The present reduction uses three spin-coupled hexagonal rings so the expensive operation is multiplication of reduced sparse operators by dense multiplicity blocks. For each of the three reflection-positive points, a numerical conjugate-gradient iteration approximately solves \((\mathcal H-36b_g)W=I\) in the invariant subspace. The numerical reverse Cholesky factors are rounded to integers, which define new, exact witnesses. The checker only reads the latter. For the square auxiliary torus the mixture of horizontal and vertical exchange anisotropies used on the older rectangle cannot improve the isotropic point, by interchange symmetry and concavity.

For 3/5 a cutting-plane optimization of the open cluster used numerical minimum eigenvectors to bound the concave objective from above, iteratively proposing new weights. The variables permit a zero total in every longer displacement class and a nonnegative multiple of the 1/2 operator. The 12-site trial was weaker. The 16-site search stopped after 121 iterations. The last LP upper estimate was approximately −0.526985 for this restricted search. This is a search diagnostic only. No certificate of optimality is claimed. The exact output is weaker than the estimated energy and does not establish the presence or absence of a spin liquid.

The files in [search](search/README.md) include the CPU solver, the search for the open cluster, exports and numerical receipts. The numerical assembly and verifier share the spin and geometry routines. As safeguards, the checker reconstructs ring components and tests the intertwiners. Additional checks described below use direct actions and trace sum rules.

### Lightweight handoff

[HANDOFF.md](HANDOFF.md) specifies the independent 4×2 example at 1/2. Its 69,652-byte JSON includes the bond table, all signed basis vectors and target matrices, and an integer fraction-free factorization \(M=L\operatorname{diag}(D)^{-1}L^t\) in each of 34 blocks. The standalone checker verifies all 256 pivots and every matrix entry by rational arithmetic. It gives −63/100 per site for \(L\ge4\), with no transfer step. This is intentionally small for formalization.

### Checks beyond the release verifier

* `check_lifts.py` applies the bit-string operator directly to **every** signed vector, including the reflected partner blocks. The reduced action agrees on all 256 handoff states and 12,870 weight-zero cluster vectors. See `LIFTS.txt`.
* `check_reduction.py` checks trace sum rules without using the witnesses. For \(h=h_0+g h_1\) the normalized traces of \(h_0,h_1,h_0h_1\) vanish, and the normalized squared norms are \(30\cdot3/16\) and \(24\cdot3/16\). This follows by orthogonality of distinct two-site Pauli words. For each outer sign and channel, the squared norm summed with carrier dimensions, divided by \(2^{18}\), is \(3\dim(d)/2\) from the two orthogonal ring contributions. The diagonal of \(\Phi_g(I)\) must agree with \(9I+2g(h_{\rm left}+h_{\rm right})\) at both orders. The fixed-point discrepancies were below \(2^{-55}\) throughout. See `REDUCTION.txt`.
* `test_exact.py` compares the packed Gram, biased encoding, rectangular transposition, signed floor and tensor contraction against direct integer arithmetic. It checks the verifier sources for bare assertions and noninteger numerical literals. See `EXACT_TESTS.txt`.
* `mutations.py` rejected **51/51** corruptions. Some are identity and schema checks, including the +1 claimed numerators. A small increase in a stored claim need not make it mathematically false. Rehashed sign, zero and off-diagonal changes reach the arithmetic tests. The independent dense LDL test also rejects a changed factor entry. See `MUTATIONS.txt`.

### Files and reproducibility

The [root README](README.md) gives exact commands. The payload consists of 315 half-cluster factors and 10 local factors with 281,025,984 total binary bytes. The three half-cluster calculations and the local calculation have **106,930 strictly positive triangular roots** in total, excluding the compact handoff. All 325 factor hashes and the metadata hash are in `certificate/CERTIFICATE_SHA256SUMS`. Metadata SHA-256 is `186f0096a15288ca0554ae816ef9c1381ee4de00a0820dcbcc3fa4aa819f107f`. The source-side manifest covers this inner manifest. No dataset, repository or code changes were published remotely.

### Per-point arithmetic receipts

The Frobenius columns give the upward integer bound on the largest block discrepancy from identity before adding the Section 4 enclosure. The denominator is \(1511157274518286468382720=20\cdot2^{76}\). The last column is an **upper** bound specific to the auxiliary 6×6 problem, rounded outward using Section 5.

| \(g\) | Smallest diagonal root | Tensor contractions | Frobenius numerator | Auxiliary upper |
|---|---:|---:|---:|---:|
| 0 | 3150330875 | 2977 | 77513189509522048169 | −0.678857633 |
| 2/5 | 3316926369 | 2977 | 54825036998622332247 | −0.529694598 |
| 1/2 | 3339738590 | 2421 | 58741922083223833499 | −0.503766092 |

For the 4×4 open cluster the minimum diagonal root is 9442897412337. The smallest diagonal surplus over the absolute off-diagonal row sum is 73699391223366985579 at the scaled integer level. All these figures are reproduced in `r4/main0.out`.

The optional [interactive envelope](envelope.html) evaluates the two chords on a 2,001-point slider with exact integer interpolation and reduced fractions. The chart coordinates are for display only. The arithmetic checker does not read this file.

## 9. Replays and resource use

The full verifier and the compact handoff were each run once under each of the three requested flag combinations. Every process exited 0. The three stdout files for each verifier compare byte for byte, and all six stderr files contain zero bytes. See [R4.txt](R4.txt) for the receipts.

| Python flags | Full run, wall milliseconds | Sampled sum of verifier process RSS, peak KiB |
|---|---:|---:|
| `-I -B` | 244208 | 3725116 |
| `-I -O -B` | 213213 | 3725088 |
| `-I -B -W error` | 208748 | 3723544 |

The main stdout SHA-256 is `9dc8133d5cce9b60319f3daf629f86de63151ab06d522371d6b3222bbf6ba1bb`. The handoff stdout SHA-256 is `638ffc272a309a1b9a0e2ae6ce2624c891447a91476b97db7ccd09bbfdafdfda`. The runner's maximum single child RSS receipt is 767304 KiB. The sampled tree figure includes shared pages once per process. Its highest value is below 4,194,304 KiB. Sampling does not constitute a continuous memory trace. The run used CPU only with CUDA devices hidden and OpenMP, OpenBLAS and MKL thread counts set to four. No Lean builds, git commits, pushes or external publication were performed.
