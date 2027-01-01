# Edge control and the four-qutrit leakage barrier

This supplement proves the statements used for the second strike. “Candidate” concerns originality. The arguments below are mathematical claims with explicit hypotheses, independent of any priority claim. The calculations in [the Python probe](astra_edges_probe.py) are exact. They check the finite examples and numerical enclosures, leaving the continuous-path arguments to the proofs here.

## STRUCTURAL_OBSTRUCTION — which space and which partition?

Write $V$ for a finite-dimensional isometric encoder, $P=VV^*$, and use the projective gate group (scalar phases identified). A block is a specified tensor factor on which arbitrary gates are allowed. For a product unitary $U$ the average leakage on the maximally mixed logical input of dimension $k$ is

$$
\ell_V(U)=1-k^{-1}\|V^*UV\|_F^2=k^{-1}\|(1-P)UV\|_F^2.
$$

The Lie algebra of the projective logical image consists, in Hermitian convention, of

$$
\left\{V^* H V\bmod \mathbb R I:\ H=\sum_j H_j,\quad H_j=H_j^*\ \text{supported on block } j,\quad [H,P]=0\right\}.
$$

Indeed differentiation gives these conditions and exponentiation supplies the converse. The group is the image of a closed subgroup of a compact matrix group and hence a compact Lie group. Dimension zero means a finite image. Detectability of each block, $V^*H_j V\in\mathbb R I$, suffices for this conclusion. It does not identify that finite group. Additional assumptions enter [Rudd’s Clifford result](https://github.com/tavisrudd/ame-lu#from-leakage-to-exact-gates) and the [odd-prime linear MDS–CSS classification](https://github.com/tavisrudd/mds-css-transversal-groups).

[Teufel, Corollary 8.5](https://arxiv.org/html/2612.48330v1#S8.SS3) acts on the **full** edge space $\mathcal G_\ell\otimes\mathcal G_r$, for $0<E<\min(\Delta_\ell,\Delta_r)$ within Theorem 2.1 and $L\ge\max(L_0,3w)$. The unitary may couple all $w$ sites at one end. The estimate is existential for each target. [Rudd, Theorem 8.1](https://tavisrudd.github.io/ame-lu/ame-lu.pdf#page=40) takes a fixed code with an AME Choi vector on **one reference plus $2m-1$ outputs**. Its path acts on the outputs only, with no recovery. The reference is not an extra physical boundary. Maximal mixing on the reference together with any $m-1$ outputs implies scalar compression there by the Choi identity. This fact needs no stabilizer assumption.

## NEW_LEMMA_CANDIDATE — lift a whole path, and test the incompatibility

Use the single-end recovery isometry $T_\ell$ of [Teufel, Proposition 8.1, (94)](https://arxiv.org/html/2612.48330v1#S8.SS1) in this lowest band. Let

$$
\Phi(H)=T_\ell^*(H\otimes I)T_\ell,\qquad \widehat H=H\otimes I_{\mathcal G_r}.
$$

Extend $\Phi$ by the identity on the remaining physical sites. Testing (94) on a Hermitian observable gives $\|V^*\Phi(H)V-\widehat H\|\le\delta\|H\|$ with $\delta=Ce^{-cw}$. This is a single linear unital completely positive map for all $H$. Since $\Phi(H)^2\le\Phi(H^2)$, expanding the square gives

$$
\|\Phi(H)V-V\widehat H\|^2\le 3\delta\|H\|^2.
$$

For any piecewise smooth logical path from identity with $\dot W=-iH_tW$, generate a physical path by $\dot U=-i\Phi(H_t)U$ from identity. Duhamel’s formula bounds the uniform implementation error by $\sqrt{3\delta}\int\|H_t\|\,dt$ and peak leakage by $3\delta(\int\|H_t\|\,dt)^2$. This avoids a continuous choice of polar extensions in (102). For every target a logarithm of norm at most $\pi$ gives a bounded-length path. Approximate endpoints need not preserve the band exactly.

For any region $X$ define

$$
d_X=\sup_{A_X=A_X^*,\ \|A_X\|\le1}\inf_{z\in\mathbb R}\|V^*A_X V-zI\|.
$$

If an $X$-supported unitary implements a logical gate with both $+1,-1$ eigenvalues to operator error $\epsilon$ on the code, test its Hermitian part on the two eigenvectors. The expectations are respectively at least $1-\epsilon^2/2$ and at most $-1+\epsilon^2/2$, by expanding the squared vector errors. Therefore $d_X\ge1-\epsilon^2/2$. Detectable $X$ forces $\epsilon\ge\sqrt2$, sharp for a logical involution by the physical gate $iI$. A nontrivial Teufel edge admitting the stated control has $d_X\to1$.

## VERIFIED_EXACT — rank tests at fixed number of blocks

The [replay](astra_edges_probe.json) complexifies the local generators, tests both off-diagonal blocks, then measures the rank gained by appending compressed matrix entries modulo the scalar line. Real Hermitian and imaginary Hermitian parts stay in the preserving algebra, so this complex rank equals the real Lie dimension. Rational coordinates use orthogonal unnormalized columns.

| Physical blocks | Code | Projective logical Lie dimension |
|---|---|---:|
| 2 qubits | Full | 6 |
| 2 qubits | Span of $\lvert00\rangle+2\lvert11\rangle,\ \lvert01\rangle+3\lvert10\rangle$ | 0 |
| 4 qubits | Full | 12 |
| 4 qubits | Span of $\lvert aabb\rangle$ | 2 |
| 4 qubits | Common $+1$ space of $X^{\otimes4},Z^{\otimes4}$ | 0 |
| 3 qutrits | AME encoder below | 0 |

The two rank-four examples on four qubits have identical block dimensions and logical dimension. Four independent exact edge spins can also be realized by two disjoint gapped chains with free end factors and bulk spins pinned by independent one-site projections. Selecting a subcode of free spins imposes an extra encoding condition. No claim about a phase transition of a connected chain follows from selecting such a subcode.

## NEW_LEMMA_CANDIDATE — sharp diagonal minimax

Fix $\omega=e^{2\pi i/3}$, and over $\mathbb F_3$ set

$$
V|x\rangle=3^{-1/2}\sum_y |y,x+y,x-y\rangle .
$$

The six two-coordinate projections of the Choi support are bijections. For a continuous product path of diagonal gates starting at identity let $d_{xy}=A_y B_{x+y} C_{x-y}$ be its phases. Its survival is $\sum_x|\sum_y d_{xy}|^2/27$. Each row has the same phase product over $y$. Divide out a continuous common cube root of that product, initially one. Each row now describes a diagonal $SU(3)$ matrix.

At an exact endpoint the three entries of each row must coincide, hence they equal a cube root of unity. A projectively nontrivial logical endpoint forces some row to move from $I$ to $\omega^{\pm1} I$. Its trace meets zero or a ray at angle $\pm\pi/3$. A cube-root rotation maps either such ray to the negative real axis and preserves determinant one. For real trace $t$, the characteristic polynomial of an $SU(3)$ matrix is $z^3-tz^2+tz-1$, so one eigenvalue is $1$ and $t\ge-1$. Thus this row has trace modulus at most one at the crossing. The other two have modulus at most three. Leakage reaches at least $1-(1+9+9)/27=8/27$.

For equality take $f=(t,t,-2t)$, $0\le t\le2\pi/3$, and fix $a=1$. The local phase **angles** on sites $y,u,v$ are $f_y/3,f_{u-a}/3,f_{a-v}/3$. On the code triples they sum to $\mathbf 1_{x=a} f_y$, since three distinct indices sum the full vector to zero. This gives the exact logical endpoint $\operatorname{diag}(1,\omega,1)$ and

$$
\ell_V(t)=\frac4{27}(1-\cos 3t),\qquad \max_t\ell_V(t)=\frac8{27}.
$$

## NEW_LEMMA_CANDIDATE — unrestricted product paths exceed $127/500$ for every AME(4,3) Choi state

Let $V$ now be any encoder with an AME(4,3) Choi state. Take a continuous product-unitary path between exact physical endpoints distinct up to phase. Left multiply by the adjoint of the initial gate, preserving leakage. Write $U=\bigotimes_{j=1}^3 U_j$, $p_j=1-|\operatorname{Tr}U_j/3|^2$. By [Rudd, Proposition 8.2](https://tavisrudd.github.io/ame-lu/ame-lu.pdf#page=40), the sum of the endpoint defects is at least two, so the path crosses $\sum_jp_j=3/5$. All estimates below concern that crossing. Set $M=V^*UV$, $\tau=\operatorname{Tr}/3$ on qutrit matrices, $\|A\|_2^2=\tau(A^*A)$, $d=|\tau(M)|$, $e=\|M-\tau(M)I\|_2$. Survival is $d^2+e^2$.

Here is a direct check of the endpoint step for four parties. Include the conjugate logical gate on the reference so the joint gate fixes the Choi vector. Measure all four local gates in eigenbases on this state. Their eigenvalues $Z_i$ are pairwise independent unit-modulus random variables with product one. Write $s_i=|\mathbb E Z_i|$. Complementary pair products of the $s_i$ are equal. If any vanishes, at most one is nonzero, giving at least two traceless outputs. Otherwise all four equal $s$. The case $s=1$ would be a scalar gate. Project $Z_1Z_2$ in probability $L^2$ onto the constant and the four mutually orthogonal centered variables formed from $Z_1,Z_2,\bar Z_3,\bar Z_4$. Each centered variable has squared norm $1-s^2$. Each inner product with $Z_1Z_2$ has modulus at least $s-s^3$ by pairwise independence and the product identity. Thus $1\ge s^4+4s^2(1-s^2)$, forcing $s^2\le1/3$.

**A three-variable inequality.** For qutrit matrices $B_j$, two-output maximal mixing and Cauchy–Schwarz across one versus two outputs imply

$$
\left|\frac{\operatorname{Tr}[P(B_1\otimes B_2\otimes B_3)]}3\right|
\le\prod_j \|B_j\|_2.
$$

If all three matrices are Hermitian and centered, the right side can be multiplied by $1/\sqrt2$. To prove this, normalize each nonzero matrix to $\|B_j\|_2=1$ and measure in their eigenbases on $P/3$. The three indices are pairwise independent and uniform. Given the third index $k$, let $M_k$ be three times the conditional joint probability matrix of the first two. Each $M_k$ is doubly stochastic and $\sum_kM_k$ is the all-ones matrix. Write $M_k=\sum_{\sigma\in S_3}\lambda_{k\sigma}P_\sigma$ as a convex combination of permutation matrices. The numbers $\sum_k\lambda_{k\sigma}$ equal a common $a$ for even permutations and $1-a$ for odd ones. Indeed every even and odd pair shares one entry, covered by precisely those two permutations.

Let $u,v$ be the first two eigenvalue lists divided by $\sqrt3$. These are unit vectors in the zero-sum plane. On this plane cyclic permutations rotate by $120^\circ$, so the sum of $(u^T P_\sigma v)^2$ over each parity class is $3/2$. By convexity $\sum_k (u^T M_k v)^2\le3/2$. The conditional mean of the first two outcomes' product is $u^T M_k v$. Taking its inner product against the third eigenvalue list in uniform measure and applying Cauchy–Schwarz proves the claim.

For the displayed code the probe also checks the projector directly. Invert the third output label. The code consists of cyclic translation orbit sums of triples with coordinate sum zero. Thus its projector is $\frac19\sum_{v\in\mathbb F_3^2} W_v^{\otimes3}$ with $W_{a,b}=\omega^{ab/2} X^a Z^b$, $X|j\rangle=|j+1\rangle$, $Z|j\rangle=\omega^j|j\rangle$. In this case pairing opposite Weyl coefficients of centered Hermitian matrices also gives the factor $1/\sqrt2$ by Parseval and Hölder.

**Control the real part of a cubic term.** Fix local phases so $c_j=\tau(U_j)=\sqrt{1-p_j}>0$, and write $Y_j=U_j-c_jI=H_j+iK_j$ with centered Hermitian parts. Then $2c_jH_j=p_jI-Y_j^*Y_j$. The three eigenvalues of the normal $Y_j$ sum to zero. Their lengths form a possibly degenerate triangle, so Heron’s identity gives $\sum |y|^4\le(\sum |y|^2)^2/2$. Consequently $\|H_j\|_2^2\le p_j^2/(8c_j^2)$. Put $\alpha_j=\sqrt{p_j/(8(1-p_j))}$.

Single and double centered terms vanish by the AME marginals, giving $\tau(M)=T+S$ with $T=\prod c_j$ and $S=\operatorname{Tr}[P(\bigotimes_jY_j)]/3$. We have $|S|\le\sqrt{\prod p_j}$. The real part contains the terms with zero or two $K$'s since tensor products of Hermitian matrices have real expectation. Therefore

$$
|\Re S|\le\sqrt{\prod p_j}\,(\sum_j\alpha_j+\prod_j\alpha_j)/\sqrt2.
$$

Cauchy–Schwarz and convexity give $\sum_j\alpha_j\le\sqrt{(3/5)(2+5/2)/8}<0.581$, since the sum of $1/(1-p_j)$ on this simplex is maximal at a vertex. The multiplier of $\sqrt{\prod p_j}$ above is less than $0.42$ by AM–GM. Applying AM–GM to $T$ and $\prod p_j$ now gives

$$
d^2\le(4/5)^3+(1/5)^3+2(0.42)(4/25)^{3/2}<(303/400)^2.
$$

**Use the full family of reference tests.** Take any $0\le t\le1$. Choose the reference matrix $R$ with $\|R\|_2=1$, $|\tau(R)|=t$ to align its transposed scalar and traceless parts with the duals of the corresponding parts of $M$. This attains $|\tau(R^T M)|=dt+e\sqrt{1-t^2}$. The bound immediately before [Rudd, (8.2), pp. 41–42](https://tavisrudd.github.io/ame-lu/ame-lu.pdf#page=41) yields, for $r>1$,

$$
dt+e\sqrt{1-t^2}\le At+B\sqrt{1-(1-r^{-2})t^2},
\quad A=(1-r^{-3})(4/5)^{3/2},\quad B=r^{-2}(4/5+r^2/5)^{3/2}.
$$

For completeness, replace each of the four factors (including the reference) by its scalar part plus $z$ times its centered part. The Choi expectation is $f(z)=a+bz^3+cz^4$ by maximal mixing on each pair. At $|z|=r$, balanced-cut Cauchy–Schwarz bounds its modulus by the product of the four normalized Hilbert–Schmidt norms. Average at $z=r\xi$ where $\xi$ equals one with probability $1/r$ and otherwise is uniform on the cube roots of unity. The average is $a+r^3(b+c)$. Hence $|f(1)|$ is bounded by $(1-r^{-3})|a|$ plus $r^{-3}$ times that product. AM–GM on the three output factors, using their mean defect $1/5$, gives the displayed inequality.

Move $At$ to the left. The vectors $(t/r,\sqrt{1-t^2})$ cover all directions in the nonnegative quadrant. Duality gives $e^2+r^2(d-A)_+^2\le B^2$. With $r=8/3$ we have $A<339/500$, $B^2=125/576$. The function $x^2-r^2(x-339/500)_+^2$ is increasing on $0\le x\le D=303/400$. Hence

$$
\max_t\ell_V(U(t))>1-D^2-125/576+(64/9)(D-339/500)^2
=9148459/36000000>127/500.
$$

The proof uses the additional qutrit constraint on $d$ before maximizing over reference tests. It does not establish the same improved constant for arbitrary local dimension.

## NEW_LEMMA_CANDIDATE — independent physical enlargements preserve the barrier

Let $J_i:\mathbb C^q\to\mathcal H_i$ be arbitrary independent isometries. For an AME encoder $V$ take the enlarged encoder $W=(\bigotimes J_i)V$. This includes one edge factor per independent chain with the opposite edge fixed. A physical product path $B=\bigotimes B_i$ compresses to contractions $C_i=J_i^*B_iJ_i$. Its survival on $W$ equals $q^{-1}\|V^*(\bigotimes C_i)V\|_F^2$. Count every departure from the enlarged code as leakage. At an exact endpoint the single-block marginal $J_i J_i^*/q$ is preserved, so each $C_i$ is unitary. Require distinct projective actions on the used factors, since a change on an unused complement can be invisible.

* For a barrier less than $1/q$, if any singular value is zero, survival is at most $1-1/q$ by the one-block marginal. Otherwise the polar unitaries are continuous. At a fixed time survival is convex in each singular value with the singular vectors held fixed. If survival exceeds $1-1/q$, raising any singular value to one cannot decrease survival, by comparison with its value at zero. Iterate over all singular values. Thus both qutrit bounds transfer, including the diagonal bound when the compressions are diagonal.
* For general $m,q$, a zero factor gives leakage one. Otherwise normalize each compressed factor by its normalized Hilbert–Schmidt norm, at most one. The resulting product's squared compressed norm bounds actual survival from above. After translating by the initial compressed adjoints, Proposition 8.2 separates the endpoints. Equation (8.1) of Rudd uses only unit normalized Hilbert–Schmidt norms, so the same estimate (8.2) applies along the normalized path, even for nonunitary factors. The same crossings give $\max\ell_W\ge\max\{1/4,1-(55/24)(16/25)^m\}$. Entangled ancillary resources shared between blocks are outside this argument.

## NEW_LEMMA_CANDIDATE — one path and two leakage measurements

Consider three independent chains satisfying Teufel's hypotheses with three-dimensional left ground factors. This is a conditional application of the edge theorem. It requires no assertion of a gap for a particular spin model. Fix the opposite factors in pure states, let $J_i$ encode the selected left factors into the respective chains, and use the explicit outer qutrit code above. Let $D_i(t)$ be its diagonal path and $B_i(t)$ the physical path generated on the first $w$ sites of each chain by the preceding lift. Write $\eta$ for the largest uniform error of the three lifts on their respective full edge bands. For fixed path lengths $\eta=O(\sqrt\delta)$. Telescoping the three tensor factors gives

$$
\max_t\ell_{\text{full band}}(B(t))\le9\eta^2,
\qquad
\max_t\ell_{W}(B(t))\le 8/27+6\eta.
$$

The second bound uses the difference of two squared norms of contractions. For a lower bound one must handle the approximate endpoint. At the final parameter put $Y=B_iJ_i$, $Z=J_iD_i$. These isometries differ by at most $\eta$. The block operator $F=ZY^*+(I-ZZ^*)(I-YY^*)$ satisfies $\|F-I\|\le3\eta$ by expanding the difference of projections. For $3\eta<1$ its unitary polar part $L$ sends $Y$ to $Z$, since $FY=Z$ and $F^*FY=Y$. Its distance to the identity is at most $6\eta$ by the singular-value bounds on $F$. Interpolate from $I$ to $L$ along principal eigenangles. Each intermediate unitary stays within $6\eta$ of $I$.

Append these three interpolations on the left of the endpoint gates. This is a comparison path on whole independent blocks, used solely to apply the exact endpoint bound. During the appended segment the encoded action differs from the desired exact endpoint by at most $21\eta$, so leakage there is at most $(21\eta)^2$. Whenever this is at most $127/500$, the exact enlarged-code bound forces

$$
\max_t\ell_{W}(B(t))>9148459/36000000
$$

on the original path. Thus exponentially good full-band control and a positive leakage barrier for the selected subcode can coexist on the very same chain ends, with the same physical controls.

## OPEN_FRONTIER

For the explicit qutrit endpoint the unrestricted minimax lies between $9148459/36000000$ and $8/27$. The $SU(3)$ row argument treats diagonal paths only. Establishing equality or constructing a better nondiagonal path remains open here. All exact path bounds concern a fixed code. Teufel’s lift can preserve the full band to high accuracy while losing a constant fraction of a separately selected AME subcode.
