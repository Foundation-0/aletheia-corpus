# LPI-506 · Orbit rank, boundary sensitivity and observable information

**Ring N5 × M2 · Phase 1 · 1 January 2027**
[Exact checks](astra_n5_exact.py) · [Machine-readable receipt](astra_n5_receipt.json) · [N5 inputs](raw_t0/n5/)

The local dimension of a QGK feature, the memory of a gated recurrence and the information available to a decoder each depend on **which map is observed**. Below, `PROVED_EXACT` includes derivations and explicitly attributed input theorems. `REFUTED_CLAIM` identifies the exact statement a witness rules out. `NEW_THEOREM_CANDIDATE` marks extensions with hypotheses still to test. `ACTIONABLE_UPGRADE` contains proposed checks only. No priority claims are intended.

## A · Rank at every exponent

### PROVED_EXACT · A1. Orbit, stabilizer and parameter map

Let $N=2^\eta\ge2$, $D=N^2-1$, $\mathcal V=\mathrm{Herm}_0(N)$ over $\mathbb R$, with inner product $\operatorname{tr}(XY)$. Write $U=e^{-iH}$, $f_\rho(H)=U\rho U^*$ and $\mathfrak k_\rho=\{X\in\mathcal V:[X,\rho]=0\}$. Multiplication by $-i$ identifies $\mathcal V$ with $\mathfrak{su}(N)$. For the group map $U\mapsto U\rho U^*$ differentiate $Ue^{-isX}$ at zero. The result is $-iU[X,\rho]U^*$.

If the distinct eigenvalues of $\rho$ have multiplicities $m_1,\ldots,m_s$, the stabilizer consists precisely of block unitaries preserving these eigenspaces, with total determinant one. Each Hermitian block has $m_j^2$ real coordinates, and the trace removes one. Consequently
$$
 K_\rho=S\Big(\prod_j U(m_j)\Big),\qquad
 \dim\mathfrak k_\rho=\sum_j m_j^2-1,\qquad
 d_\rho=\operatorname{rank}_{\mathbb R}D_U(U\rho U^*)=N^2-\sum_j m_j^2. \tag{A1}
$$
This is equality at **every group element**. At a projector $P=\psi\psi^*$ the tangent consists of $w\psi^*+\psi w^*$ for $w\perp_{\mathbb C}\psi$. Indeed, in the splitting $\mathbb C\psi\oplus\psi^\perp$ only the two conjugate off-diagonal blocks survive, and the displayed matrix sends $\psi$ to $w$. Hence the orbit is $\mathbb{CP}^{N-1}$ of real dimension $2N-2$. For the ket the stabilizer is $SU(N-1)$, giving $2N-1$. These identifications use transitivity, obtained by completing a unit vector to an orthonormal basis and correcting the determinant on its complement.

For any differentiable ansatz $H(\theta)$, the chain rule bounds the rank by $\min(d_\rho,\operatorname{rank}D_\theta H)$ **everywhere**. In [QGK §§3–4](https://arxiv.org/html/2602.00361v2#S3) and the [fidelity path](raw_t0/n5/QGK/kernels/qgk.py#L54-L60), $\psi=\mathbf{1}/\sqrt N$ and $k(x,y)=\operatorname{tr}(P_xP_y)$. For $H=\sum_j(Wx+b)_j\hat H_j$ replace the second bound by $\operatorname{rank}W$ for an input derivative. The following counts use **all** $D$ independent Hamiltonian coordinates at a regular exponential. The nullity column is a lower bound elsewhere.

| $\eta$ | $N$ | $D$ | Ket | Projector | Nullity | Fraction | Simple spectrum | Ratio to pure |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|2|3|3|2|1|33.3%|2|1|
|2|4|15|7|6|9|60.0%|12|2|
|3|8|63|15|14|49|77.8%|56|4|
|4|16|255|31|30|225|88.2%|240|8|

The pure nullity is at least $(N-1)^2$, fraction $(N-1)/(N+1)$. Its kernel can rotate with $H$. No fixed list of individual trainable weights, dataset-wide nullity, or gradient-variance law follows.

**Minimal stabilizer.** Since $\sum m_j^2\ge\sum m_j=N$ with equality precisely at simple spectrum, the full flag orbit has rank $N(N-1)$ iff the stabilizer is a maximal torus of dimension $N-1$. The gain over the regular pure map is $N/2=2^{\eta-1}$. Full density rank is unnecessary, as $\operatorname{diag}(3,2,1,0)/6$ shows. Positivity alone is insufficient, as $\operatorname{diag}(2,2,1,1)/6$ gives 8. For a *parameter* derivative one must also satisfy A2 below. A mixed probe changes the feature and requires a specified readout, for example the PSD kernel $\operatorname{tr}(\rho_x\rho_y)/\operatorname{tr}(\rho^2)$. This is a Hilbert–Schmidt overlap. The pure-state fidelity implementation does not automatically compute it.

### PROVED_EXACT · A2. Exact resonance criterion, including noncommuting probes

Write $H=\sum_a h_a E_a$ with **distinct** energies and possibly high-rank projections. Differentiation of the convergent exponential series, or integration of the linearized propagator, gives
$$
 DU_H[X]=-iU L_H X,\qquad L_H X=\int_0^1 e^{isH}Xe^{-isH}\,ds,\qquad
 Df_\rho(H)[X]=-iU[L_H X,\rho]U^* .
$$
Indeed the variation of $e^{-itH}$ solves $Y'=-iHY-iXe^{-itH}$ with $Y(0)=0$. In block $ab$ the multiplier is
$$
 \ell(h_a-h_b),\qquad \ell(u)=\frac{e^{iu}-1}{iu}=e^{iu/2}\frac{\sin(u/2)}{u/2},\qquad \ell(0)=1 .
$$
Thus a repeated energy is regular on its entire block. Let $R_H$ be the real Hermitian subspace supported **only** between distinct energies with equal exponential phase. On each such conjugate block pair $L_H$ vanishes, and on every other pair it is invertible. Hence $\ker L_H=R_H$ and $\operatorname{im}L_H=R_H^\perp$. Put $T_\rho=\mathfrak k_\rho^\perp$ and $M=L_H(\operatorname{im}D_\theta H)$. Then
$$
 \boxed{\ \operatorname{rank}D_\theta f_\rho
 =\dim M-\dim(M\cap\mathfrak k_\rho)
 =d_\rho-\dim(T_\rho\cap M^\perp).\ } \tag{A2}
$$
The second equality takes the orthogonal complement of $M+\mathfrak k_\rho$. Full orbit rank is equivalent to $M+\mathfrak k_\rho=\mathcal V$, rank zero to $M\subseteq\mathfrak k_\rho$. With all generators the exact loss is $\dim(T_\rho\cap R_H)$. A singular exponential can therefore leave the observable rank unchanged. The regular set is open dense since the real analytic determinant of $L_H$ equals one at zero.

**Simultaneously diagonal case.** In a common eigenbasis, repeating energies according to multiplicity, each surviving real two-plane has two equal Hilbert–Schmidt singular values
$$
 |\lambda_i-\lambda_j|\,|\ell(h_i-h_j)|,\qquad i<j.
$$
The rank is twice the number of pairs with unequal $\lambda_i,\lambda_j$ and energy difference $h_i-h_j$ outside $2\pi(\mathbb Z\setminus\{0\})$. Near $2\pi m$, $m\ne0$, the factor is $|\delta|/(2\pi|m|)+O(\delta^2)$ at detuning $\delta$. A simple spectrum can be poorly conditioned. More sharply, if $\lambda_1<\cdots<\lambda_N$ are probabilities with minimum gap $s$, then $1\ge sN(N-1)/2$ by summing $\lambda_j\ge(j-1)s$. Equality forces the normalized arithmetic progression starting at zero. Strictly positive probes can approach this bound.

**Complete collapse.** With full controls and any nonscalar $\rho$, rank zero holds iff $e^{-iH}$ is scalar and $\rho$ is scalar on each exact energy block with no cross-block entries. To prove necessity, $M$ contains the traceless block-diagonal algebra, so commuting with it forces that block form (one can adjoin the identity). Across two different phases every rectangular block survives and forces equality of the two scalars. If two or more phases occur, the complete multipartite graph is connected and $\rho$ would be scalar. Sufficiency follows directly. For simple $\rho$ the criterion becomes $[H,\rho]=0$ and all $N$ energies distinct in **one** residue class modulo $2\pi$. In particular
$$
 \rho=\tfrac1{10}\operatorname{diag}(4,3,2,1),\qquad H_*=\pi\operatorname{diag}(-3,-1,1,3)
$$
gives $12\to0$ from $H=0$, although $U_*=-I$ acts identically on states. With the flat pure probe the same change gives $6\to3$. At the shell only independent relative phases move. For $\pi(0,0,2,4)$, centered by subtracting its mean, the same diagonal mixed probe retains rank 2. The repeated energy matters.

### PROVED_EXACT · A3. Two refinements of the intersection formula

**Pure support law.** Call $a$ occupied when $\psi_a=E_a\psi\ne0$. If the occupied energies meet at least two exponential phases, the loss is **zero**, including on resonant shells. Otherwise let $p$ be the total dimension of the occupied phase, $m$ the summed dimensions of its occupied energy spaces and $s$ their number. Then
$$
 \boxed{\quad (2N-2)-\operatorname{rank}Df_P(H)=(s-1)+2(p-m).\quad} \tag{A3}
$$
For the proof intersect $w\psi^*+\psi w^*$ with $R_H$. Vanishing diagonal blocks imply $w_a=i c_a\psi_a$ with $c_a$ real on occupied energies. Across distinct phases the vanishing blocks equate occupied $c_a$'s and kill every vacant $w_a$ linked to an occupied energy. With two occupied phases, connectivity and $w\perp\psi$ force $w=0$. In a single phase, $\sum_a c_a\|\psi_a\|^2=0$ is the only real constraint there, and vacant spaces in that phase contribute two real freedoms per complex dimension. This counts the entire intersection.

**Generic relative orientation for simple probes.** Let $b=\dim R_H=2\sum_{a<b':\, e^{-ih_a}=e^{-ih_{b'}}}\operatorname{rank}E_a\operatorname{rank}E_{b'}$. For a fixed energy list and generic choice of the eigenbasis of a simple probe relative to $H$,
$$
 \boxed{\quad\operatorname{rank}Df_\rho(H)=N(N-1)-\max(0,b-N+1).\quad} \tag{A4}
$$
Here is a proof that accounts for the restricted rotations of a Cartan subalgebra. For **any** real subspace $W\subset\mathcal V$, consider $D_U X=\operatorname{diag}(U^*XU)$ on $W$. Its maximum rank $r$ occurs on an open dense set by analyticity. Suppose $r<\min(\dim W,N-1)$. Generically its image contains no coordinate difference $e_i-e_j$. Indeed, containment on the maximal-rank set is the vanishing of augmented $(r+1)$-minors. If any one difference were always contained, permutations of the basis would force every difference into every maximal image, a contradiction. Intersect the finitely many open dense exclusions.

At such a basis, the image annihilator contains a real diagonal $C$ with all entries distinct by avoidance of finitely many proper hyperplanes. Take $0\ne X\in\ker D_U$ inside $W$. Along any curve $Ue^{tA}$ with $A$ skew-Hermitian, extend $X$ smoothly in the kernel by solving on an invertible $r$-minor. Differentiate and pair with $C$. The term containing $X'$ vanishes, leaving $\operatorname{tr}(C[U^*XU,A])=0$ for all $A$. Thus $[C,U^*XU]=0$. A diagonal matrix with zero diagonal is zero, contradicting $X\ne0$. This proves $r=\min(\dim W,N-1)$. Take $W=R_H$, since $T_\rho$ in a simple eigenbasis is exactly the zero-diagonal space. Common phases do not affect conjugation, so the argument also works in $SU(N)$.

**Four-dimensional test.** Center the energies $\pi(0,2,1/2,1)$. There is one resonant pair. A commuting simple probe has rank 10. Rotate its eigenbasis by the four-point Fourier matrix. Diagonals of the two lost generators in that basis are proportional to $(1,0,-1,0)$ and $(0,1,0,-1)$, so the loss vanishes and the rank is 12. Both cases have the same exponential singularities. At $H_*$ the rotated simple probe retains rank 3. The [checks](astra_n5_exact.py) compute real commutator ranks on the surviving blocks and test A3 on 75 support patterns.

### PROVED_EXACT · A4. The precise Spin(6) link

The [#661 source, lines 1584–1597](../pr_worktrees/silicon_laws_skewbrace_g2/studies/silicon-laws-skewbrace-g2/Spin6G2QuotientWall.lean#L1584-L1597) records the dimension arithmetic of the transitive $S^7$ action. The [quadratic and axis results](../pr_worktrees/silicon_laws_skewbrace_g2/studies/silicon-laws-skewbrace-g2/Spin6G2QuotientWall.lean#L1796-L1826) concern invariance. The exact bridge is the stabilizer inclusion and the Hopf fibration
$$
 SU(3)\ \subset\ S(U(1)\times U(3))\ \subset\ SU(4)=\mathrm{Spin}(6),
 \qquad S^1\longrightarrow S^7\longrightarrow\mathbb{CP}^3.
$$
The ket orbit has $15-8=7$ dimensions and its orbit **space under the group** is a point. Passing to projectors divides the ket orbit by its phase circle, giving $15-9=6$. The quotient of the projector orbit by the whole group is again a point. These distinctions exclude an identification with the six-sphere $G_2/SU(3)$.

For the group identification, the real fixed space of the conjugate-linear Hodge star on $\Lambda^2\mathbb C^4$ has dimension six. The volume-preserving unitary action commutes with star and gives a map to $SO(6)$. A kernel element has all pairwise eigenvalue products one, hence is $\pm I$. Equal Lie dimensions and connectedness give surjectivity. The standard simple connectivity of $SU(4)$ also follows inductively from $SU(n-1)\to SU(n)\to S^{2n-1}$ starting at $SU(2)=S^3$. This is the spin double cover. Star exchanges $e_1\wedge\mathbb C^3$ and $\Lambda^2\mathbb C^3$, so $v\mapsto v+\star v$ identifies the first summand real-linearly with the fixed space. The line stabilizer $\operatorname{diag}((\det B)^{-1},B)$ acts on $e_1\wedge\mathbb C^3$ by $B/\det B$, surjectively onto $U(3)$ with kernel $\{\pm I\}$ (choose a square root of the inverse target determinant). Thus
$$
 \mathbb{CP}^3=\mathrm{Spin}(6)/\widetilde{U(3)}\simeq SO(6)/U(3),
 \qquad\widetilde{U(3)}\cong U(3).
$$
The tilde specifies the full preimage. Writing $SU(4)=\mathrm{Spin}(6)/\mathbb Z_2$ would give the wrong group. See also [Viaclovsky's geometry notes](https://www.math.uci.edu/~jviaclov/courses/222C_Spring_2021.pdf#page=60). The stabilizer calculation generalizes in $N$. The exceptional spin isomorphism is specific to $N=4$.

### REFUTED_CLAIM · A5. Independent feature capacity and the actual spectral counterexample

1. **$D$ independent pure feature directions at one input** would contradict Eq. (A1). The paper in [§3](raw_t0/n5/2602.00361v2.txt#L302-L314) and [the discussion of Fig. 2a](raw_t0/n5/2602.00361v2.txt#L433-L440) counts Hamiltonian directions and parameters. Its literal operator count and Proposition 3.1 survive. I found no assertion there of a $D$-rank projector Jacobian. Even the weaker manifold dimension $2N-2$ is still exponential in $\eta$.
2. **Gram rank bounded by the tangent dimension** is false. Use all $e_i$ and, for $i<j$, $(e_i+e_j)/\sqrt2$ and $(e_i+i e_j)/\sqrt2$. Their projectors span the Hermitian space, since subtracting the corresponding half-sums of axis projectors leaves both off-diagonal generators divided by two. In the orthonormal Hermitian basis the resulting coefficient matrix is triangular with diagonal $1$ on axes and $1/\sqrt2$ in magnitude elsewhere. The Gram determinant is $4^{-\binom N2}$, exactly $1/4096$ at $N=4$. All are attainable with full controls by transitivity and a traceless logarithm (shift one eigenangle by a multiple of $2\pi$). The [Appendix F bound](raw_t0/n5/2602.00361v2.txt#L2185) $\operatorname{rank}K\le N^2$ is sharp. Rerunning [the M2 reconciliation code](raw_t0/probe_reconcile.py) gives 8/10. Its two failing assertions compare a **ket** finite difference of rank 7 with the **projector** cap 6. The addendum's three-way distinction is correct.
3. **The positive lower bound in [Theorem F.5, Eqs. 27–28](raw_t0/n5/2602.00361v2.txt#L2227-L2242) fails as stated.** Use one qubit, three singleton groups, $H=tZ$, $\lvert+\rangle$, and two i.i.d. bounded draws with $t\in\{0,\pi/2\}$ equally likely. The two possible states are orthogonal. Matched draws give $K=\mathbf{1}\mathbf{1}^\top$ of rank one and distinct draws give $I_2$ of rank two. In every realization the trace-normalized positive spectrum is uniform, so $\mathcal E_{\mathrm{act}}=0$, whereas the asserted lower bound is $c_1/(3r)>0$. This also defeats an expectation reading. For arbitrary sample size the point-mass law supplies a rank-one counterexample. Equation 26 survives. A valid replacement for active probabilities $p$ is $\tfrac{1}{2}\|p-\mathbf{1}/r\|_1^2\le\mathcal E_{\mathrm{act}}\le\log(r\sum p_i^2)$ by Pinsker and Jensen, in nats.
4. **Resonance forces zero KTA gradient** is false. At one qubit use $H=(\pi+t)Z$ against a fixed $H'=(\pi/4)Z$ on $\lvert+\rangle$. At $t=0$ the first exponent is resonant, yet $k(t)=\cos^2(\pi+t-\pi/4)$ has $k'(0)=1$. For the same-class target of all ones, uncentered alignment is $(1+k)/\sqrt{2(1+k^2)}$ and its derivative in $k$ is positive at $1/2$. These two exponents can be realized with a single affine map on inputs 1 and 0. Conversely, if all sample feature differentials vanish, the chain rule annihilates every differentiable Gram loss. Neither case proves a barren-plateau theorem.

### PROVED_EXACT / REFUTED_CLAIM · A6. Source-level grouping verdict

At `fc1166e46082556d49372e9ea300d2531246c8cc`, [`vgg.py:32–44`](raw_t0/n5/QGK/kernels/vgg.py#L32-L44) computes the default size $\Gamma_\eta=(2^\eta-(-1)^\eta)/3$ by its recurrence, proved immediately by substitution and base $\Gamma_1=1$. Thus $g=3(2^\eta+(-1)^\eta)$ and $g\Gamma_\eta=D$ in integer arithmetic. **The claimed default bug at line 32 is absent.**

For a supplied positive $g\le D$, lines 37 and [66–77](raw_t0/n5/QGK/kernels/vgg.py#L66-L77) take $q=\lfloor D/g\rfloor$. A nonzero remainder forces the fallback because the candidate list has at most $gq<D$ distinct indices. The fallback stride is a power of two, coprime to odd $D$, and gives a complete permutation at the tested sizes. The assertion checks distinct indices in the permutation. The nested construction then **consumes only its first $gq$ elements**. Thus exactly $D\bmod g$ are unused. [`qgk.py:29–32`](raw_t0/n5/QGK/kernels/qgk.py#L29-L32) also passes `inputs` as `groups` when both optimizer and groups are omitted. For $g=N$ the omission counts are $1,3,7,15$. At $\eta=2,g=4,w=1$ the zero-based generator IDs are $10,11,13$. The actual [ablation settings](raw_t0/n5/QGK/metrics/6-grouping.py#L19-L40) $(2,2),(5,25)$ omit 1 and 23. The API gives no warning here, but [the paragraph after Eq. 16](https://arxiv.org/html/2602.00361v2#A4) explicitly discloses unassigned remainders [in the cached text](raw_t0/n5/2602.00361v2.txt#L1637). This violates F.2 coverage **if** that condition is required. Proposition C.4 concerns the elementary basis before selection.

**Exact ranks for the actual grouping.** The instrumented index loops, with the tensor write replaced by an index record, give the following at $\phi=0$, default group count and constructor width $w=1$. These are also generic ranks in the grouped coefficients by analyticity and the attained caps.

| $\eta$ | $g$ | Groups containing no diagonal generators | Flat pure rank | Simple diagonal rank |
|---:|---:|---:|---:|---:|
|2|15|12|6|12|
|3|21|14|14|21|
|4|51|36|30|51|
|5|93|62|62|93|

For the pure certificate, act on $\mathbf{1}$ with just the indicated groups and subtract the first complex component from all others. This quotients $\mathbb C\mathbf{1}$. The real and imaginary integer rows already attain $2N-2$. For a simple diagonal state, each group with an off-diagonal entry survives, and disjoint off-diagonal supports give independence. At four qubits the default has **21 of 51** pure null directions at zero, and the mixed gain is $51/30$. Quoting $225/255$ and $8\times$ for this grouped model would be incorrect.

### ACTIONABLE_UPGRADE · A

Keep an explicit ablation mode, reporting unused IDs. For full coverage split the permutation into $D\bmod g$ blocks of size $q+1$ and the rest of size $q$, then assert coverage on **consumed** indices. Report $(g,\operatorname{rank}W,\operatorname{rank}Df,\operatorname{rank}K)$ separately with the smallest active singular value. If all $D$ local directions are required, two probes suffice at a regular full-control exponent. Use a simple diagonal state and the flat projector. A common stabilizing Hermitian must be diagonal and have $\mathbf{1}$ as an eigenvector, hence scalar and traceless, hence zero. One conjugated density alone always has at least $N-1$ null directions.

## B · A spectral gap for a recurrence and what it controls

### PROVED_EXACT · B1. The input from spin chains

Use [Teufel, §2, Theorems 2.1 and 2.3](https://arxiv.org/html/2612.48330v1#S2) as input. The model has finite-dimensional sites, periodic finite-range interaction, a unique period-$m$ invariant ground state, a simple GNS vacuum and bulk gap $\gamma>0$. Fix the cuts modulo $m$. Let $G_L=H_L-E_0(L)I$, $K_\partial=K_\ell\otimes I+I\otimes K_r$ for the half-chain excitation Hamiltonians, and $Q(E)=\mathbf{1}_{[0,E]}(K_\partial)$. For fixed $0<E<\gamma$ outside $\operatorname{spec}K_\partial$ and all sufficiently large $L$, there is a unitary $V_L$ from the finite-dimensional range of $Q(E)$ onto the corresponding open-chain spectral space, satisfying
$$
 \|V_L^*G_LV_L-K_\partial|_{\operatorname{ran}Q(E)}\|\le Ce^{-cL},\qquad
 \|V_L^*A_LV_L-Q(E)\pi_\partial(A)Q(E)\|\le Ce^{-c(L-w_\ell-w_r)}\|A\|
$$
for end observables of widths $w_\ell,w_r$ satisfying $w_\ell+w_r\le L$. The energy comparison alone counts pairs with **sum** below any fixed $E_+<\gamma$, with multiplicities and next energy at least $E_+-Ce^{-cL}$. Two individually admissible energies $3E/4$ need not form an admissible pair. There is no single asserted error constant uniform up to the threshold. At sufficiently small cutoff the register is $\ker K_\ell\otimes\ker K_r$, giving the four lowest states in the spin-one Heisenberg application. [Proposition 8.1](https://arxiv.org/html/2612.48330v1#S8) gives local recovery and mutual-information accuracy $Ce^{-cw}$ for sufficiently long chains with $L\ge3w$ under its hypotheses.

Arbitrary end terms are compared with the **same** term added to $K_\partial$ and the energy recentered. The uniform comparison requires a sufficiently large intervening length $M=L-w_\ell-w_r$. State identification requires the cutoff separation in Theorem 2.3(3), in particular $\operatorname{dist}(E,\operatorname{spec}K_\partial(B))\ge e^{-cM}$. Joint terms can couple the ends directly. Separate terms give a Kronecker sum. The low-energy dimension can change, as [the two-field example](raw_t0/n5/2612.48330v1.txt#L337-L342) already shows. Exponentially accurate representation of the boundary physics allows order-one changes **within** it.

### PROVED_EXACT · B2. An explicit bulk obstruction at ULS

At the Uimin–Lai–Sutherland point the spin-one bond $h=J+J^2$ with $J=\mathbf S_j\cdot\mathbf S_{j+1}$ equals $I+P$ for the site swap $P$. The spin $0,1,2$ channels have $J=-2,-1,1$ and swap signs $+,-,+$. This explains the $SU(3)$ symmetry directly. For context see [Itoi and Kato on the critical point](https://arxiv.org/abs/cond-mat/9605105). The following variational proof needs no critical exponent.

**Finite obstruction.** On a length-$L$ open chain both global qutrit clock and cyclic shift commute with every swap. Locally $ZX=\zeta XZ$ with $\zeta=e^{2\pi i/3}$. On any isolated spectral subspace of dimension $d$ their restrictions obey the analogous relation with $\zeta^L$. Taking determinants gives $3\mid Ld$. For $3\nmid L$ an isolated four-dimensional spectral subspace is impossible. In particular, the fourth and fifth ordered eigenvalues coincide at lengths 4 and 5. P2 reports $E_4-E_0$ (zero-based) for ULS, which does not test the needed $E_4-E_3$ gap.

**Arbitrarily low energy generated in a bulk interval.** In a translation- and $SU(3)$-invariant infinite ground state $\omega$ with vector $\Omega$, let
$$
 Q=\operatorname{diag}(1,1,-2)/3,\quad R=\sum_{j=1}^n Q_j,\quad
 \theta=2\pi/n,\quad U=\exp(i\theta\sum_{j=1}^n j Q_j).
$$
The interval can be anywhere. Invariance gives $\omega(R)=0$. Write $K$ for the GNS generator. In $\langle R\Omega,KR\Omega\rangle=\omega([R,[H,R]])/2$ only the two cut bonds contribute, each of double-commutator norm at most one, since the local charge differences are $0,\pm1$ and the swap exchanges them. Thus the energy numerator is at most one. If $\|R\Omega\|\ge\sqrt3 n/(4\pi)$, normalization yields a vacuum-orthogonal vector of energy at most $16\pi^2/(3n^2)$.

Otherwise the one-site shift satisfies $\tau U=\zeta Ue^{-i\theta R}$. Therefore $|1-\zeta|\,|\omega(U)|\le\theta\|R\Omega\|$ and $|\omega(U)|<1/2$. Average the excitation energies of $U\Omega$ and $U^*\Omega$. Conjugating a swap by the twist and averaging replaces it by $\cos(\theta(Q_j-Q_{j+1}))P$ on the $n$ bonds with nontrivial relative twist. The final endpoint contributes zero since $e^{2\pi iQ}=\zeta I$. The average is at most $n(1-\cos\theta)\le 2\pi^2/n$. Subtract the vacuum component of the lower-energy trial and normalize. Its energy is at most $8\pi^2/(3n)$.

Thus a **simple gapped** GNS vacuum is impossible under these invariances, which uniqueness among period-one ground states would imply. With a simple vacuum this forces zero gap. For example, by spectral Markov inequality a normalized trial of energy $C/n$ has at most $C/(nE)$ weight above fixed $E>0$. This is a precise bulk obstruction to uniform edge isolation. It implies neither a particular correlation power law nor a rate for a whole coupling path. The [lengths 4–6 in P2](raw_t0/n5/probe_n5_results.json) cannot settle either.

### PROVED_EXACT · B3. An exact gap equivalence for discrete dynamics

For contractions $A_t$ on a finite-dimensional Hilbert space let $\Phi(t,s)=A_t\cdots A_{s+1}$ and $\Phi(s,s)=I$. On **every** consecutive window, reindexed $0,\ldots,n$, define the local difference operator and positive history Hamiltonian
$$
 (Bx)_t=x_t-A_tx_{t-1},\quad 1\le t\le n,\qquad \mathcal H=B^*B,\quad
 g_*=\inf_{\mathrm{windows}}\lambda_{\min}(BB^*).
$$
The recurrence solves $Bx=f$ from any $x_0$, so $B$ is onto. Its zero-energy paths satisfy $x_t=\Phi(t,0)x_0$. All positive eigenvalues of $\mathcal H$ are those of $BB^*$. For unbounded window lengths,
$$
 \boxed{\ g_*>0\quad\Longleftrightarrow\quad
 \exists C<\infty,\ 0<r<1:\ \|\Phi(t,s)\|\le C r^{t-s}
 \quad\Longleftrightarrow\quad \exists m:\sup_s\|\Phi(s+m,s)\|<1.\ } \tag{B1}
$$

*Proof.* Exponential stability gives a right inverse by taking $x_0=0$ and $x_t=\sum_{s=1}^t\Phi(t,s)f_s$. Summing the norms of shifted sequences bounds its $\ell^2$ norm by $C/(1-r)$. Taking adjoints gives $g_*\ge(1-r)^2/C^2$.

Conversely pick a terminal unit $y_n$ maximizing $\|\Phi(n,0)^*y_n\|=\delta$ and set $y_t=A_{t+1}^*y_{t+1}$. Then $\delta\le\|y_t\|\le1$. Put $a_t=\sin(\pi t/(n+1))$, $a_0=a_{n+1}=0$ and $z_t=a_t y_t$ for $1\le t\le n$. Exactly $(B^*z)_t=(a_t-a_{t+1})y_t$ for $0\le t\le n$. Hence
$$
 g_*\,\delta^2\sum_{t=1}^n a_t^2\le\|B^*z\|^2
 \le\sum_{t=0}^n(a_t-a_{t+1})^2
 =4\sin^2\!\frac{\pi}{2(n+1)}\sum_{t=1}^n a_t^2 .
$$
The last equality follows from the sine addition rule. Taking $n+1\ge 2\pi/\sqrt{g_*}$ gives block norm at most $1/2$. Splitting any product into such blocks and a nonexpanding remainder proves the reverse direction. Exponential stability trivially gives a strict block contraction. ∎

For $\|A_t\|\le r<1$ the uniform lower bound $(1-r)^2$ is sharp. In the scalar case $A_t=r$, $BB^*$ is tridiagonal with diagonal $1+r^2$ and off-diagonal $-r$. Sine eigenvectors give
$$
 \lambda_j=1+r^2-2r\cos\frac{j\pi}{n+1},\qquad 1\le j\le n .
$$
At $r=1$ the minimum is asymptotic to $\pi^2/(n+1)^2$. A normalized zero path has tail norm beyond the first $w$ sites at most $r^w$, by comparing $\|x_{j+w}\|\le r^w\|x_j\|$ termwise. The scalar profile approaches equality as length grows. These are operator-norm statements on the path space.

### PROVED_EXACT · B4. A local quantum realization of the scalar bridge

There is a literal spin chain with this profile. On $L$ qubits let $b_j=\lvert0\rangle\langle1\rvert_j$ and
$$
 H_L(r)=\sum_{j=0}^{L-2}(b_{j+1}-rb_j)^*(b_{j+1}-rb_j),\qquad 0\le r<1 .
$$
The one-excitation restriction is precisely $B^*B$. A ground vector obeys $b_j\Psi=r^jb_0\Psi$, so every double lowering vanishes by commutativity at distinct sites and $b_0^2=0$. Hence the open ground space is exactly the vacuum and the normalized one-particle profile $\sqrt{(1-r^2)/(1-r^{2L})}\sum_{j=0}^{L-1}r^j\lvert j\rangle$. Its squared tail past $w$ is $(r^{2w}-r^{2L})/(1-r^{2L})$.

On the infinite line, a translation-invariant ground state has zero bond energy. Indeed, resetting a block of $m$ sites to vacuum by a local channel cannot lower the total local energy change. For Kraus operators $K_a$ this follows by summing the ground inequalities $\omega(K_a^*[H,K_a])\ge0$ and using $\sum_a K_a^*K_a=I$. The reset kills $m-1$ positive internal terms and changes two cut terms by a bounded amount. Let $m\to\infty$. By translation invariance and the reverse triangle inequality each bond expectation is at least $(1-r)^2\omega(b_j^*b_j)$. Thus every site is vacuum, giving the unique translation-invariant vacuum.

On local excitations of that vacuum, the same reverse triangle inequality in the direct sum over sites gives
$$
 \sum_j\|(b_{j+1}-rb_j)\Psi\|^2\ge(1-r)^2\sum_j\|b_j\Psi\|^2
 \ge(1-r)^2\|\Psi_\perp\|^2.
$$
The final step uses the number operator away from vacuum. The inequality extends from the local core. Long constant one-particle packets have Rayleigh quotient tending to $(1-r)^2$. The bulk gap is exactly $\gamma=(1-r)^2$. Tensor a reflected independent copy at each site and add the two commuting Hamiltonians. The open ground space is now exactly $2\times2$ with opposite exponential profiles and the same bulk gap. At $r=1$ the normalized profile is uniform. **This construction** relates a decay gap to a quantum gap. A general trained recurrence has no such supplied spin Hamiltonian.

### PROVED_EXACT · B5. Sharp finite-horizon quantization bounds

Use value-by-key state matrices, Euclidean vector norms, spectral norms for multipliers, and Frobenius norms for states. The [Gated Delta Rule, Eq. 8](https://arxiv.org/html/2412.06464v1#S3.SS1) and the ideal real-arithmetic update underlying [FlashKDA's reference](raw_t0/flashkda/repo/tests/torch_ref.py#L205-L241) have the form
$$
 P_t=I-\beta_t k_tk_t^\top,\quad M_t=D_tP_t,\quad
 S_t=S_{t-1}M_t+B_t,\qquad B_t=\beta_t v_t k_t^\top,\qquad y_t=S_t q_t .
$$
Use $D_t=\alpha_t I$ for GDN and diagonal channel retention for KDA. Apply §B3 after transposing rows, $A_t=M_t^\top$. Decay precedes correction. Assume $0\le\beta_t\|k_t\|^2\le2$ and $\|D_t\|\le r_t\le1$. The eigenvalues of $P_t$ are one on $k_t^\perp$ and $1-\beta_t\|k_t\|^2$ along the key. Thus $\|M_t\|\le r_t$. For scalar retention and key dimension at least two, $\|M_t\|=|\alpha_t|$. The update omitting $\alpha_t$ has **no strict one-step gap** in that case.

The uniform gap $\Delta=1-\sup_t r_t>0$ suffices for Eq. (B1). It is unnecessary. At $D_t=I,\ \beta=1$, alternating unit coordinate keys in two dimensions kill every two-step history, while repeating $e_1$ preserves $e_2$ forever. More precisely, with scalar retention one and $0<\beta_t\|k_t\|^2<2$, a finite block has norm one iff its keys fail to span the key space. Equality of the endpoint norms forces equality at every step, hence orthogonality to each key and a constant vector. Uniform exponential stability requires a **uniform** strict block bound. Fixed-size recurrent state exists even at zero gap. Forgetting is the additional guarantee.

**Exact defect transport.** Let hats denote a second implementation, $E_t=\widehat S_t-S_t$, $\delta M_t=\widehat M_t-M_t$ and similarly for other variables. Let $\xi_t$ be the actual local arithmetic residual of the hatted update. Define $F_t=S_{t-1}\delta M_t+\delta B_t+\xi_t$ and $R_{s,T}=\widehat M_{s+1}\cdots\widehat M_T$, with $R_{T,T}=I$. Subtraction and induction give
$$
 E_T=E_0R_{0,T}+\sum_{s=1}^T F_sR_{s,T},\qquad
 \delta y_T=E_T\widehat q_T+S_T\delta q_T. \tag{B2}
$$
There is no small-error approximation. Fused chunks can use measured residuals on their chunk boundaries. With $F_0=E_0$, independently selectable $\|F_s\|_F\le f_s$ and fixed propagators, a scalar read $\langle C,E_T\rangle_F$ obeys the **exact** worst case
$$
 \sup|\langle C,E_T\rangle_F|=\sum_{s=0}^T f_s\|C R_{s,T}^\top\|_F. \tag{B3}
$$
Choose each defect aligned with the corresponding adjoint matrix. For one shared weight perturbation $F_s=\mathcal L_s(\delta W)$ the exact linearized worst case on a Frobenius ball of radius $\epsilon$ is instead $\epsilon\|\sum_s\mathcal L_s^*(C R_{s,T}^\top)\|_F$. Cancellation occurs **before** taking that norm.

If $\|\widehat M_t\|\le r<1$ and $f_s\le f$ for $s>0$, then
$$
 \boxed{\ \|E_T\|_F\le r^T\|E_0\|_F+ f\,G_T(r),\qquad
 G_T(r)=\sum_{j=0}^{T-1}r^j=\frac{1-r^T}{1-r}\le\min(T,\Delta^{-1})\ } \tag{B4}
$$
where here $\Delta=1-r$. Multiply the actual per-step bounds for nonuniform gates. A single defect $d$ sites before the end costs at most $fr^d$, and discarding all but the last $w$ defects costs at most $fr^wG_{T-w}(r)$ plus the initial term. Constant keys $e_1$ and aligned defects in the $e_2$ column attain every bound before the final minimum. The decay length is $1/(-\log r)$ for $0<r<1$. At fixed $T$ the gain tends to $T$, while the infinite-horizon gain diverges as $1/\Delta$. Exponential explosion requires expansion elsewhere. For instance, taking $D=I,\ \beta\|k\|^2=3$ gives a factor $-2$ along the key.

**Error by source.** A computable budget follows from
$$
\begin{aligned}
 \delta M&=\delta D\,P+\widehat D[-\delta\beta\,kk^\top-\widehat\beta(\delta k\,k^\top+\widehat k\,\delta k^\top)],\\
 \delta B&=\delta\beta\,vk^\top+\widehat\beta(\delta v\,k^\top+\widehat v\,\delta k^\top),\\
 \|F_t\|_F&\le\|S_{t-1}\|_F\|\delta M_t\|+\|\delta B_t\|_F+\|\xi_t\|_F
\end{aligned}
$$
where the last line bounds the actual defect size. A nominal $r$ with multiplier uncertainty $\epsilon_M$ certifies at worst $r+\epsilon_M$. At $\epsilon_M\ge1-r$ this certificate fails and the actual gap is undetermined. Recheck the hatted gates directly. A quantizer need not reduce the gap.

### PROVED_EXACT · B6. Different critical exponents for values, keys and decay

Fix $S_0=0,\ \|q_T\|=1,\ \|k_t\|\le1,\ 0\le\beta_t\le1$ and key dimension at least two. For scalar retention set $p_t=\prod_{t<j\le T}\alpha_j$. Define $w_T=q_T,\ w_{t-1}=P_t w_t,\ c_t=\beta_t k_t^\top w_t$. Then
$$
 y_T=\sum_t p_t c_t v_t,\qquad
 \|w_t\|^2-\|w_{t-1}\|^2=\beta_t(2-\beta_t\|k_t\|^2)(k_t^\top w_t)^2\ge c_t^2 .
$$
Thus $\|c\|_2\le1$. **Every unit vector $c$ is realizable** with $\beta_t=1$. Work backwards, choosing a unit key with $k_t^\top w_t=c_t$. The remaining squared norm before the choice is $\sum_{j\le t}c_j^2$, so this is feasible even when the remaining vector is zero. For open sigmoid ranges the endpoint values are interpreted as limits. Cauchy–Schwarz now gives exact suprema over keys, betas and admissible value vectors, comparing runs with those keys and betas held equal.

| Perturbation | Sharp terminal readout supremum |
|---|---|
| Values only, $\|\delta v_t\|\le\epsilon_t$ | $\| (p_t\epsilon_t)_t\|_2$ |
| Two scalar schedules $p,p'$, same $\|v_t\|\le V$ | $V\|p'-p\|_2$ |
| Derivative in a common scalar retention $r$, same value bound | $V\sqrt{\sum_{j=1}^{T-1}j^2r^{2j-2}}$ |

Choose $c$ along the coefficient vector and align the values or value errors to attain equality. At $r=1$ these scale as $\epsilon\sqrt T$ for uniform value errors and $V\sqrt{(T-1)T(2T-1)/6}$ for the common-gate derivative. The latter is a **local** gain. The exact finite difference is the second row. For fixed $r<1$ its infinite-horizon derivative limit is $V\sqrt{(1+r^2)/(1-r^2)^3}$ by differentiating the geometric series. For diagonal $D_t$ with norm bounded by $r>0$ the value upper bound still holds with $p_t=r^{T-t}$. Use $w_{t-1}=D_tP_tw_t$ and telescope the squared norms of $w_t/r^{T-t}$. The scalar case attains the class supremum.

**Key-only errors can grow linearly.** In two dimensions let $D_t=rI,\beta_t=1,\ v_t=\sigma_t=(-1)^t,\ q_T=e_2$, with baseline $k_t=e_1$ and perturbed $\widehat k_t=(c,\sigma_t s)^\top$ where $c^2+s^2=1,\ c>0$. The original read is zero. Write the perturbed row as $\sigma_t\widehat k_t^\top+a_t(-\sigma_t s,c)$. Projection gives $a_1=0$ and $a_t=r[2sc+(c^2-s^2)a_{t-1}]$, whence
$$
 \widehat y_T=s+2rsc^2\sum_{j=0}^{T-2}[r(c^2-s^2)]^j,\qquad
 \left.\partial_s\widehat y_T\right|_0=2G_T(r)-1 .
$$
At $T=32$, $(c,s)=(9999,200)/10001$ gives exact rational outputs rounding to $0.059946,\ 1.067605,\ 1.244623$ for $r=1/2,99/100,1$. A readout threshold of $1/2$ flips in the last two cases. The calculation uses synthetic inputs.

The local gain has matching order over the class, even allowing diagonal retention. Put $N_j=G_T(r^j)$, $\|v_t\|\le V$ and $\|\delta k_t\|\le\epsilon$. Interpolate keys on the straight segment in the unit ball. At each point put $X_t=S_{t-1}D_t,\ a_t=X_t k_t$. Expanding $S_t=X_t+\beta_t(v_t-a_t)k_t^\top$ gives
$$
 \|S_t\|_F^2\le r^2\|S_{t-1}\|_F^2+\beta_t(\|v_t\|^2-\|a_t\|^2).
$$
Thus $\|S_t\|_F\le V\sqrt{N_2}$ and, multiplying by $r^{T-t}$ and summing, $\sum_t r^{T-t}\beta_t\|a_t\|^2\le V^2N_1$. For the actual backward $w_{t-1}=D_tP_tw_t$, telescoping gives $\sum_t\beta_t(k_t^\top w_t)^2/r^{2(T-t)}\le1$. The key derivative is the sum of
$$
 \beta_t[(v_t-a_t)(\delta k_t^\top w_t)-X_t\delta k_t(k_t^\top w_t)] .
$$
The first group costs at most $2V\epsilon N_1$ by weighted Cauchy–Schwarz. The second costs at most $rV\epsilon N_2$ by the backward bound and $\sum_t\beta_t r^{2(T-t)}\le N_2$. Integrating gives $V\epsilon(2N_1+rN_2)$. This last constant is an upper bound, with matching **order** for the derivative from the alternating keys. At fixed nonzero perturbation the difference is also bounded by $2V\sqrt{N_2}$ by applying the state bound to both runs. The $r=0$ case follows by continuity.

### REFUTED_CLAIM · B7. A token gap cannot choose Ajax's decoder layers

[Ajax's published sweep](raw_t0/n4/p2_pewdiepie/how-ajax-was-made.html#L336-L357) reports 67 sensitive modules, covering all 48 combined `in_proj_qkv` and `in_proj_z` modules and linears at decoder indices $\{0,1,30,31\}$. Seven standard exclusions include the small gates, giving 74 BF16 entries and 133 W4. The reported GAIA change is $-2.5\pm4.3$ points, compared with losses of 4.4 and 7.8 for the two pure W4 configurations. This is a measured allocation. [Qwen3.5's forward path](https://github.com/huggingface/transformers/blob/main/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L556-L667) separates how the projections enter. Keys and values write, a query reads, `z` gates the normalized output, `a` sets decay and `b` sets beta. A sensitive `z` can have **zero** direct same-block state derivative.

Let $h_{\ell+1}=F_\ell(h_\ell)$ denote an entire decoder block on the sequence. Its depth Jacobian $J_\ell$ includes the residual path. At a fixed prefix the first-order influence of an additive error after block $\ell$ on a final scalar margin with gradient $u$ is
$$
 \epsilon_\ell\,\|(J_{31}\cdots J_{\ell+1})^*u\| .
$$
This is sharp on an independent Euclidean ball. For finite errors the secant Jacobians along the perturbed segments give the analogous propagation identity, or use Lipschitz constants. No bound on these $J_\ell$ follows from the token $M_t$ alone.

* An exact countermodel keeps $M_t=\tfrac12(I-e_1e_1^\top)$ in every block and passes the affected scalar through a skip with gain $a$. Its terminal sensitivity is $a^{31-\ell}$. Choose $a=1,1/2,2$ to obtain equal, late-dominated or early-dominated sensitivities at identical token gaps. Set the readout orthogonal to the distortion or quantize already representable weights for zero loss. An arbitrary internal module can dominate by scaling its injection alone.
* A precise sufficient model for the observed **ordering** has two independent depth paths propagating an error to opposite endpoint reads with common factor $0<r<1$ per layer, equal local error budgets and aligned unit gains. Its exact scalar sensitivity is $w_\ell=r^\ell+r^{31-\ell}$. It is symmetric and $w_\ell-w_{\ell+1}=(1-r)(r^\ell-r^{30-\ell})>0$ for $\ell<15$. The four largest are exactly $0,31,1,30$. Protecting those four is optimal for equal-cost elimination of four independent worst-case defects. A threshold in $(w_2,w_1)$ selects the same set. Neither those paths nor that threshold are established for Ajax. A single causal terminal read has only the right-hand decay.

[**Tadpole** §3 and §5.3](https://arxiv.org/html/2605.15284v2) distinguish spatial crop boundaries and rollout time. The [skip scales](raw_t0/n5/tadpole/tadpole/architecture/p3d/skip_wrapper.py#L39-L59) start at zero and the [latent residual multiplier](raw_t0/n5/tadpole/tadpole/model/dft.py#L123-L128) starts at one. With the added maps zero, the base composition is $\mathcal D_0\mathcal E_0$, with possible latent sampling. Exact identity would require perfect reconstruction. Taking $\mathcal E_0(x,y)=x,\ \mathcal D_0(x)=(x,0)$ disproves that implication. Taking a base map $x\mapsto(1+\varepsilon)x$ shows small one-step error can compound. The measured skip ablation and the [uncropped encoding choice](raw_t0/n5/2605.15284v2.txt#L321) do not establish a depth gap.

### NEW_THEOREM_CANDIDATE · B8. A testable condition for transferring the ordering

For a class of trained stacks, test whether normalized module-to-margin gains $s_\ell$ admit a common two-path approximation $|s_\ell-a w_\ell|\le b$ with $a>0$ and $2b<a(w_1-w_2)$ over the target prefix set. The top-four set follows immediately by subtraction **if** the approximation holds. Existence of this representation for a causal residual stack is open here. To infer a required precision one additionally needs a cost, actual BF16 and W4 error sets, a margin and a tie rule. No checkpoint-level bound was supplied.

### ACTIONABLE_UPGRADE · B

On matched prefixes measure actual hatted block products, separate direct query and output-gate terms, and aggregate shared-weight adjoints by module as in Eq. (B3). Record the full depth gain and compare long and short histories at equal token budgets. Test the endpoint set against interior swaps and ablate `qkv` and `z` separately at fixed storage. A strict greedy logit margin $m>2\|\delta\mathrm{logits}\|_\infty$ certifies the same winner, sharp by moving the best two logits oppositely. Once prefixes differ the fixed-prefix comparison no longer applies. Retain the empirical sweep as baseline.

## C · What a gate preserves and what an observer can recover

### PROVED_EXACT · C1. A necessary and sufficient split for universality

Use left-associative application with $X=X_2=S\star F$. The [source rules](raw_t0/n5/lean-ski/Ski/SFReify.lean#L62-L90) close the following steps under both application contexts.
$$
 Sxyz\to xz(yz),\qquad F a y z\to y\ (a=S,F),\qquad
 F(uv)yz\to zuv\quad(uv\in G).
$$
The full gate $G_{\mathrm{SF}}$ permits just $Sx,Sxy,Fx,Fxy$. Only the head and arity must be exposed. Children need not be normal. For example $F(S\Omega)yz\to zS\Omega$ even for divergent $\Omega$. Normal forms are hereditarily exposed.

**Gate theorem.** Keep the other rules fixed and let $G\subseteq G_{\mathrm{SF}}$ be any set depending only on the tested first argument. Every closed SF term is reachable by **directed** reduction from some binary tree of $X$ leaves iff $X\in G$.

**Conservation argument.** Protect an $S$ leaf exactly when it is the left child of a literal $S F$ node. Let $e(t)$ count unprotected $S$ leaves. Every $X$-tree has $e=0$. In an $S$ step only $z$ is duplicated, so $e'\le e+e(z)\le2e$. An atomic $F$ step can only discard unprotected leaves or preserve them. A compound step satisfies $e'\le e+\mathbf{1}_{uv=X}$, since the only protected edge it can split is the tested root. A redex cannot lie inside a literal $S F$ node. A surrounding application can create new protection but cannot sever an old pair during a contextual step. Consequently
$$
 e(t_m)\le\sum_{j:\ X\text{ split at }j}2^{\#\{S\text{ steps after }j\}} .
$$
With no $X$ split the result can never be the atom $S$. In fact the first $X$ split releases one bare $S$ as an argument. This is a gated zero invariant. Leaf count itself changes by $|z|-1$ under $S$, by $-2-|z|$ under atomic $F$ and by $-1-|y|$ under compound $F$.

**Construction using only that split.** Set $A=XX,\ B=AX$. The two-step macro
$$
 Bt\ \to\ F X A\,t\ \to\ t S F
$$
will be written $\Rightarrow$. Parentheses below delimit arguments, so $B(BB)X$ uses ten $X$ leaves.
$$
\begin{aligned}
 B(BB)X&\Rightarrow B B S F X\Rightarrow B S F S F X\Rightarrow S S F F S F X\\
 &\to X(F F) S F X\to F S ((F F)S) F X\to F F S X\to S,\\[2pt]
 B(B(B(XB)))&\Rightarrow B(B(XB)) S F\Rightarrow B(XB) S F S F\\
 &\Rightarrow X B S F S F S F\to F S (B S) F S F S F\\
 &\to (B S) S F S F\Rightarrow S S F S F S F\\
 &\to S S(F S) F S F\to S F ((F S) F) S F\\
 &\to F S (((F S) F)S) F\to (F S)F S\to F .
\end{aligned}
$$
These take 10 and 15 primitive steps. Substitution into the two children of any application proves completeness by structural induction. No confluence hypothesis for arbitrary $G$ is needed. In full SF [`SFBasis.lean:66–137`](raw_t0/n5/lean-ski/Ski/SFBasis.lean#L66-L137) gives $e_F=A B B$ in seven steps and $e_S=e_F X e_F(e_F e_F)$. Its displayed strategy contracts four unshared $e_F$ copies then uses two more steps, or 30 in total. Leftmost-outermost takes 23. The ten-copy construction shortens that witness.

**Exact minimum copies, a finite proof.** Let $T_1=\{X\}$ and $T_n=\bigsqcup_{j=1}^{n-1}T_j\times T_{n-j}$ with a root application. The unique root split proves exhaustiveness. [`sf()` and `trees()`](astra_n5_exact.py) enumerate by this recursion, check each Catalan count, and fail the computation on any unresolved term. All recorded runs terminate. Full SF has [Church–Rosser and unique normal forms](raw_t0/n5/lean-ski/Ski/SFConfluence.lean#L410-L421). The $X$-only system is left-linear with no nonvariable overlaps. Indeed its only compound pattern tests the inert $S F$ and its two atomic tests are disjoint. Disjoint steps commute and a nested step in a pattern variable can be repeated in every surviving copy after the outer step, giving the usual parallel reduction diamond. Thus one terminating normalization per term excludes all other normal answers.

| Allowed compound first arguments | Trees checked | Largest step count | First $S$ copies (witness count) | First $F$ copies (witness count) |
|---|---:|---:|---:|---:|
| Full SF, $n\le10$ | 6,918 | 35 | 10 (2) | 8 (2) |
| $X$ only, $n\le13$ | 290,512 | 107 | 10 (1) | 13 (1) |

These are minima in **copies**, distinct from minimum reduction length and from the [unique basis of size at most two](raw_t0/n5/lean-ski/Ski/SFBasis.lean#L357-L365). For the latter, the pure-$S$ and pure-$F$ fragments cannot introduce the opposite atom. Trees over $F S$ remain such trees since the only possible root contraction is $(F S)yz\to y$. This exhausts the other five generators. These fragment invariants persist even under unrestricted splitting, contrary to the exclusivity claim in the [M2 ledger](M2_SYNTHESIS_LEDGER.md#L31).

### REFUTED_CLAIM · C2. Unrestricted splitting preserves confluence

Take $T=F(F S S F)F F$. Reducing inside first gives $F S F F\to F$. Splitting the hidden redex immediately gives $F(F S S)F$, a distinct irreducible term. Thus dropping the gate breaks confluence.

**Sharp extension.** Among gates uniform in the head and number of arguments, full SF is maximal for confluence. Suppose a new whole class $h\in\{S,F\}$ of arity $3+r$ is admitted. Set $K=F F,\ A_0=F,\ A_{j+1}=K A_j$. Use $t=S K K A_r$ for head $S$, or $t=F F A_r F$ for head $F$, and append $r$ copies of argument $F$. Both reduce to $F$. Write $t=uv$. Then $F t S S\to^*F F S S\to S$ while the added split gives $S u v$, whose head and two arguments persist forever. They cannot join. This proof is limited to whole head/arity classes.

### PROVED_EXACT · C3. Rice, zero output and silence

[PR #273, `TreeComputability.lean:174–212`](https://github.com/sigilante/lean-ski/blob/500af94367e96faac1a9b6ba4b0a9c6ebeab5fa6/Ski/TreeComputability.lean#L174-L212) is on cached branch `origin/kiri/tree-computability`, distinct from master `55ff814`. **Zero `Classical.em`** means the proof avoids excluded middle. The statement defines no emission semantics. Two precise readings follow.

Write $\simeq$ for SF conversion. Suppose $P$ is invariant under conversion, $P(a)$ and $\neg P(b)$. An internal decider would be a closed $D$ such that $P(t)\Rightarrow Dt\simeq\mathrm{true}$ and $\neg P(t)\Rightarrow Dt\simeq\mathrm{false}$ for all closed live terms. Apply the fixed-point combinator to the abstraction of $x\mapsto D x b a$. This gives $u\simeq D u b a$. Assuming $P(u)$ implies $u\simeq b$, a contradiction. We have proved $\neg P(u)$. Now $u\simeq a$ forces $P(u)$, a second contradiction. This proof needs no case split on $P(u)$.

* **Emit a designated zero.** Choose a normal code $Z=F$ by convention. Put $\mathrm{Emit}_0(t)\iff t\to^* Z$. By confluence this is $t\simeq Z$. Witnesses $F,S$ give internal undecidability by the proof above, also for its negation with swapped witnesses. The positive event is externally semidecidable by enumerating finite reductions.
* **Emit nothing.** If any normal answer counts as output, silence means $\neg\mathrm{WN}(t)$. Weak normalization is conversion invariant by Church–Rosser. Use the branch's $S$ and non-weakly-normalizing `sf7` as witnesses, swapping for silence. A timeout certifies neither silence nor a negative answer. Literal rule counts behave differently. $F X S (F F)\to (F F) S F\to S$ uses one split, while $S$ itself uses none. A trace count is not conversion invariant.
* **Restricting syntax to $X$-trees does not rescue a decider in full SF.** For any $t$, C1 constructs an $X$-tree $e\to^*t$. Invariance transfers the answer and congruence gives $De\simeq Dt$. A decider correct on those inputs would decide all terms. This argument keeps the evaluator fixed to full SF.
* **Normal inputs.** [`eqSF_spec`](raw_t0/n5/lean-ski/Ski/SFReify.lean#L528-L535) computes equality on normals, hence the test against $Z$. [Live quotation](raw_t0/n5/lean-ski/Ski/SFReify.lean#L785-L796) and [leaf counting](raw_t0/n5/lean-ski/Ski/SFBasis.lean#L624-L639) are structural there. Total internal quotation of live syntax would have to distinguish $I S\simeq S$ by nonconvertible AST codes under a congruence. This is impossible. Strong normalization also lies outside the Rice premise, since $F F S\,\mathtt{sf7}\to S$ can diverge by reducing its last argument forever. The branch proves that obstruction separately in [lines 230–241](https://github.com/sigilante/lean-ski/blob/500af94367e96faac1a9b6ba4b0a9c6ebeab5fa6/Ski/TreeComputability.lean#L230-L241). None of these results forbids parsing finite quoted input data.

### PROVED_EXACT / REFUTED_CLAIM · C4. What separates the residual arms

The [#104 specification](../lpi494_weft104_bayt43_kernels103_128/raw_t0/weft_loom_104_body.md#L8-L30) makes arm B invariant-only and arm C output-only for the residual. Fix all public conditions, including requested answer language. Let $h=h(C(x))$ be the information passed from the reasoning core. On finite support, with unrestricted decoding and no other channels, a target $Y$ is realizable by B iff it is constant on every $h$-fiber. For C replace $h$ by $(h,R)$. Necessity is equality of decoder inputs, sufficiency is a lookup per fiber. For either information variable $Z$ the optimal accuracy equals $\sum_z\max_y\Pr[Z=z,Y=y]$ by optimizing independently at each observation. Randomization cannot improve it.

Take normal terms $p=S K S,\ q=S K K,\ K=F F$. For any closed $x$,
$$
 p x\to K x(S x)\to x,\qquad q x\to K x(K x)\to x .
$$
Under the explicit conceptual encoding that retains just this action modulo conversion, both encode identity. Their ASTs differ and their leaf counts are 4 and 5. On the balanced pair, B scores at most $1/2$ on quotation or size. C scores 1 with the single syntax bit indicating whether the **last argument is atomic**. That bit is available by parsing before discarding the surface. Conversely, both arms can return the common action. General SF contexts distinguish the terms, so the separation requires the stated encoding. Even retaining a normal form can discard quotation information, as $F S F S\to F$ and $F$ show.

If a required **core decision before decoding** differs inside one $C$-fiber, C also fails on that decision. A quantitative variant lets $C$ encode an $n$-bit table and $R$ an index $i$. If $h(C)$ is the decoder's only other input, exact recovery of $C_i$ for all indices forces $h$ injective, since any collision differs at some index. This costs at least $n$ fixed-length bits. An adaptive core allowed to request the index can receive $\lceil\log_2 n\rceil$ bits and send one answer bit. This is a communication separation for that interface. The #104 protocol treats semantically meaningful indices as potential conceptual data, so this variant tests a deliberately lossy split.

**Refuted inference.** Rice alone ranks neither learned architecture, language generalization nor FLOPs. A B encoder retaining distinguishable ASTs on the finite test has no such collision. An unrestricted C decoder can perform further computation. The [prior local #104 audit](../pr_staging/COMMENT_WEFT_104_AUDIT_DNP.md) remains `DO_NOT_PROMOTE`. These exact tests leave its empirical result unchanged.

### PROVED_EXACT · C5. Chirality, one bit, and an exact receipt

The [formal-v1 specification, §4.2](raw_t0/n5/neural-geometry-mitnc/writing/Structural_Neural_Observability_Academic_Paper_v4_0.md#L287-L313) concerns distance preservation. For commensurate units use $\alpha=1$ and empty calibration. Otherwise on disjoint calibration pairs fit $\alpha=\sum d_M d_F/\sum d_F^2$ with positive denominator. On evaluation pairs the error is the mean of $|d_M-\alpha d_F|/(d_M+\epsilon_F)$ with the prescribed positive regularizer. The score is one minus the clipped error. A Euclidean isometry preserves every distance, so either policy gives $\alpha=1$ for identical distances and
$$
 \mathrm{PSE}_{v1}=0,\qquad \mathrm{PS}_{v1}=1 .
$$
The [Neon P4 code](raw_t0/n5/probe_n5_exact_operators.py) actually takes a maximum of absolute differences. Its zero certifies that every numerator vanishes here, but that maximum is a different metric in general. Its determinant uses three vectors from the coordinate origin. Freely translated clouds need an affine correction.

**Integral witness.** Take the ordered points $0,e_1,2e_2,3e_3$ and their negatives. The six squared distances in lexicographic pair order are $1,4,9,5,10,13$ in both. The oriented determinant
$$
 V_{ijkl}=\det[x_j-x_i,\ x_k-x_i,\ x_l-x_i]
$$
changes from $6$ to $-6$. The signed tetrahedron volume is $V/6$. All edge lengths are distinct, so any distance-preserving relabeling must fix each edge and hence each vertex. This also disproves proper congruence without labels.

**P4 replay.** Draw the 12 points with NumPy 2.6.0 seed 2027 and convert each binary64 coordinate to its exact dyadic fraction. All 66 squared distances are pairwise distinct and unchanged by negation. The original first-three determinant is approximately $-1.74593548$. The affine first-four determinant is exactly
$$
 \frac{32504446602560882269506704317772031978088429973921}
 {23384026197294446691258957323460528314494920687616}
 \simeq1.3900278048064143 .
$$
The mirror negates both. This refutes **chiral completeness** of distance-only observations. It leaves the specified distance measurement correct.

**Minimality and completeness.** For labeled full-affine-rank clouds in $\mathbb R^3$ with all squared distances, exactly one extra bit is necessary and sufficient modulo translations and proper rotations. Anchor a label $i$. Polarization gives every entry of the edge Gram matrix as $(d_{ij}^2+d_{ik}^2-d_{jk}^2)/2$. Equal Grams give a well-defined linear isometry of spans since the squared norm of every linear combination agrees. At full rank this determines a unique element of $O(3)$. Choose the lexicographically first independent ordered triple of edges, found by a positive Gram minor. Its determinant magnitude is already fixed by $V^2=\det G_{\mathrm{triple}}$. Equal signs force the isometry to have determinant $+1$. Reflection reverses the sign and preserves the Gram, proving necessity. At lower affine rank one can flip the unused orthogonal complement to obtain a proper extension, so no extra bit is needed for this equivalence. The claim assumes complete distances and correspondence. A scalar PSE or sparse pair list plus a bit need not determine shape. In $d$ dimensions use a $d$-edge determinant. A single 3-form cannot provide universal orientation in higher dimension.

**What #660 supplies.** The [real Bargmann product in #660](../pr_worktrees/gtz63_real_barrier_sign_mixed/studies/gtz63-real-barrier-sign-mixed/Gtz63RealBarrierSignMixed.lean#L40-L65), $(u\cdot v)(v\cdot w)(w\cdot u)$, is reflection-even. Its real phase defect vanishes. It cannot restore this bit. The determinant in the same source and [#661's oriented triple](../pr_worktrees/silicon_laws_skewbrace_g2/studies/silicon-laws-skewbrace-g2/Spin6G2QuotientWall.lean#L450-L470) give the right signed quantity on the corresponding three-frame. An exact link to quantum overlaps uses Pauli matrices and $A(u)=(I+u\cdot\sigma)/2$. From $(u\cdot\sigma)(v\cdot\sigma)=(u\cdot v)I+i(u\times v)\cdot\sigma$,
$$
 4\operatorname{tr}(A(u)A(v)A(w))=
 1+u\cdot v+v\cdot w+w\cdot u+i\det[u,v,w].
$$
This is a Gaussian-rational calculation on rational edges. Unit vectors give projectors, arbitrary edges give Hermitian encodings. The orientation is the **imaginary** part times four. Complex conjugation of a set of pure projectors preserves every QGK pair overlap and reverses the imaginary triple trace. Thus an orientation-sensitive observation genuinely requires more than the pairwise fidelity matrix.

### ACTIONABLE_UPGRADE · C

For #104 keep an externally quoted original AST or the required residual before normalization. Validate a normal certificate structurally, and return unknown on exhausted reduction budgets. Measure quotation, semantic answers and required intermediate decisions separately with the same public inputs. Count retained bits and decode cost.

For oriented metrology, keep formal-v1 unchanged. Add a separately versioned receipt with ordered labels, units, declared coordinate scale, complete squared distances as reduced integer pairs with positive denominators, the deterministically selected frame and its sign or rank-deficient status. Serialize in one fixed order and integer encoding. With identical rational input this calculation has zero floating-point drift. If inputs are uncertain, enclose determinant arithmetic in rational intervals and release a sign only when zero is excluded. For a fixed-grid conversion require every input uncertainty interval to lie in one rounding cell before promising identical ticks. The [reported Inkling G4 replay discrepancy](raw_t0/n5/neural-geometry-mitnc/writing/Structural_Neural_Observability_Academic_Paper_v4_0.md#L901) of $5.773\times10^{-15}$ arose in host numerics. Rationalizing two already distinct outputs does not make them equal. Neither generic Euclidean square roots nor the original ridge pipeline become rational by changing a digest.

## Reproduction and scope

Start in the report directory. The first command uses the pinned inline dependencies. The last command reads the branch file without switching the checkout.

```bash
uv run --no-project astra_n5_exact.py | diff -u astra_n5_receipt.json -
uv run --no-project --with numpy==2.6.0 python -B raw_t0/n5/probe_n5_exact_operators.py | diff -u raw_t0/n5/probe_n5_results.json -
git -C raw_t0/n5/lean-ski show 500af94367e96faac1a9b6ba4b0a9c6ebeab5fa6:Ski/TreeComputability.lean | sed -n '174,323p'
```

The [independent checks](astra_n5_exact.py) use exact symbolic matrices, rationals and finite trees. They eliminate invertible real two-plane multipliers before computing full-control ranks. The VGG probe executes a digest-pinned slice of the cached Python index logic, with no quantum simulation. Float approximations are labeled, P4's RNG is a source of fixed input coordinates, and the archived N5 NumPy probe is a numerical replay. The general theorems rest on the proofs above. Inputs were the [N5 map](DISCOVERY_MAP_N5_INFER_GEOM_SKI.md), [M2 geometry map](M2_MAP_GEOM_SKI_00361.md), [M2 compute map](M2_MAP_ARXIV_COMPUTE_TRIAD.md) and linked primary files. No Lean build, PR draft, Grok call, GPU experiment or upstream change.

## Executive receipt

1. Pure rank is at most $2N-2$ everywhere, with 225 of 255 null directions at four qubits under full control.
2. The $6/15$ Spin(6) result follows by removing the Hopf phase. Gram rank can still be 16.
3. Resonance loss is $\dim(T_\rho\cap R_H)$. The same four-level shell gives $12\to0$ and $6\to3$.
4. Simple spectra attain $N(N-1)$ with sufficient controls. The four-qubit default reaches 51 at zero.
5. Line 32 is sound. Nondivisor omissions are disclosed. QGK F.5's positive lower bound fails.
6. Uniform exponential product decay is equivalent to a uniform gap of the history operator. A scalar spin realization gives $(1-r)^2$.
7. ULS admits bulk trials of energy $O(1/n)$. Token contraction cannot prescribe Ajax's BF16 list.
8. Splitting $X_2$ alone suffices. Minimum copies for $(S,F)$ are $(10,8)$ in full SF and $(10,13)$ with only this split.
9. Rice excludes a total live zero test. One retained syntax bit separates the two #104 arms on a controlled pair.
10. P4 scores zero on a mirror. One exact orientation bit completes labeled full-rank 3D distances.
