# ASTRA-8 · Spinor loops and HexODE under operator tests

**Decision.** Pilot signed preconditioning on a frozen equilibrium branch. Keep the torque sign check for stopping. Do not train with the proposed residual alone or budget a solver on the assumption of a 0.82 contraction. The most important empirical counterexample is on the actual released champion. On validation board 14 a pair of Stage 2B inputs separates by **1.81× in one tick**, even though the paper-style directional gain is **0.709**.

| Claim | Verdict | What survives |
|---|---|---|
| Hopf ceiling | `SHARPENED` | Exact signed linear crossing on an invariant plane, sharp robust lower bound on products of two-spheres. A nonlinear Hopf needs more. |
| Equilibrium integral | `PROVED_WITH_STRONGER_HYPOTHESIS` | Exact iff the **specified** generator is positive stable for invertible mobility. The true transpose changes the precession sign. |
| Universal acceleration | `FALSIFIED_COUNTEREXAMPLE` | Forward settling time 17.75 → 7.375 or 42.50 on the same non-normal example. |
| Antipodal zero / descent | `PROVED_EXACT` / `FALSIFIED_COUNTEREXAMPLE` | The false zero disappears. A whole hemisphere has zero tangent gradient. |
| Conformal step | `PROVED_EXACT` | Rational state map, fixed-field order two with the stated commuting or symmetric rotation. Field preprocessing can cost square roots. |
| Dyadic halving / unconditional 12 FLOPs | `PROVED_WITH_STRONGER_HYPOTHESIS` / `PARTIAL` | Halve the normalized boost and Cayley coordinates on a common axis. Cost depends on cached norms and counting convention. |
| Quaternion WY | `PARTIAL` | Ordered affine scan and compact product proved for a specified reconstruction. Issue #1 omits the full recurrence. |
| Causal spectrum / ExactXAXB | `PROVED_EXACT` | Finite block-triangular spectrum. Neither transient gain nor nonlinear convergence follows. |
| Chiral energy / pseudo-Huber | `PROVED_WITH_STRONGER_HYPOTHESIS` | Reciprocal energy, positive damping, variational force before signed scales and routing. No unconditional discrete stability. |
| Champion 16/16 below 0.82 | `PARTIAL` | CPU stage A 16/16, B 15/16. Euclidean contraction of the deployed B map is `FALSIFIED_COUNTEREXAMPLE`. |
| Peel-to-PRNG as identification | `FALSIFIED_COUNTEREXAMPLE` | Intervention sensitivity is measurable. Physical uniqueness needs identifiability and excitation. |

**Evidence boundary.** Local sources only. No third-party performance number is promoted to a replication. CPU only, `CUDA_VISIBLE_DEVICES=""`, one numerical thread, virtual address limit 2,600,000 KiB per process. No GPU calls, CUDA builds or Lean builds. Raw clone unchanged. The standard-library tests, separate AVX2 replay and planned GPU study are distinct.

Paths below are relative to [the harvested files](../portal_dec30_evaccorp_jugendtraum/raw/). **P** is `spinor_loop_transformer.txt`, lines 1–3, 1381–1559, 1610–1810, 1918–1939, 1975–2099, 4905–4970, 7132–41, 8191–8210, 8525–55. The spinor checkout `0430bbc2ae9c56a2e8de5e0813cb010916cd4782` supplies a PDF and README. **I** is [the full feedback](../portal_dec30_evaccorp_jugendtraum/raw/theory-feedback.md), also in `spinor_issue_1_body.md` after an eight-line preface. **H** is `HexODE` at `e62e94ab0b183ff630d902e62c436748659ec076`. **M** and **R** denote its `paper/hex_chiral_pde_complete_monograph.tex` and `paper/prng_peeling_algorithm.tex`. Line references are to these local versions.

## A1 · What crosses the imaginary axis

I 37–39 gives

$$
\operatorname{tr}(A_{\mathrm{LLG}})=-2(\alpha\bar\lambda-\gamma c),\qquad
\left(\frac{|\gamma|}{\alpha}\right)_{\mathrm{Hopf}}
=\frac{\lambda_1+\lambda_2}{2\,\|\mathcal K_A\|}.
$$

**Signs.** I specifies the trace, leaving the frame orientation implicit. Take $J_sv=s\times v$, $J_2=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ in positive tangent frames, $P_s=I-ss^\top$, $f=P_sH$, $B=\alpha I+\gamma J$, $\alpha>0$. P (B.3) and M 203–204 use $\dot s=\omega(H\times s)+\gamma_{\rm P}P_sH$, hence $\alpha=\gamma_{\rm P},\ \gamma=-\omega$. At a zero $H_i=h_i s_i$,

$$
(Df)_i[u]=P_i\sum_j D_jH_i[u_j]-h_i u_i,\qquad
K_{ij}=h_i\delta_{ij}I-P_iD_jH_i|_{T_j},\qquad M=-BK .
$$

Indeed $DP[u]H=-h u$ there and $(DB)f=0$. For conservative fields this $K$ is the constrained Hessian. Arbitrary projected field derivatives allow non-symmetric $K$. These statements concern real tangent coordinates with common rates.

**Plane proof.** Write $K=S+A$, $S=S^\top$, $A=-A^\top$. On a closed two-plane with $S=\mathrm{diag}(\lambda_1,\lambda_2)$ and $A=cJ_2$,

$$
p_M(z)=z^2+[\alpha(\lambda_1+\lambda_2)-2\gamma c]z+
(\alpha^2+\gamma^2)(\lambda_1\lambda_2+c^2).
$$

Both non-leading coefficients must be positive for decay. For $S\succ0,c\ne0$ the wall is reached **only for $\gamma c>0$**. The frequency is the square root of the constant term and the derivative of the real part with respect to $\gamma$ is $c$. For $c=0$ there is no finite wall. If $\det K<0$, e.g. $S=\mathrm{diag}(1,-3),c=1$, the origin is already a saddle. For $S=\mathrm{diag}(1,4),c=1$ the non-normal block crosses at $+5/2$ with determinant $145/4$ and stays stable at $-3$. The valley threshold in I follows for $c=0$ from a negative quadratic discriminant, $|\gamma|/\alpha>|\lambda_2-\lambda_1|/(2\sqrt{\lambda_1\lambda_2})$. With skew, use the full discriminant above.

**Sharp product theorem.** Let $J^\top=-J,\ J^2=-I$ and $S\succ0$ with its two *globally smallest* eigenvalues $\lambda_1\le\lambda_2$. For any finite number of spins, including non-normal $K$,

$$
|\gamma|\,\|A\|_2<\alpha(\lambda_1+\lambda_2)/2
\quad\Longrightarrow\quad -BK\ \text{is Hurwitz}.
$$

At $\gamma=0$ accretivity gives stability. Neither $K$ nor $B$ can be singular, so the first loss along a ray needs a nonzero imaginary pair. Let $U$ be an orthonormal basis of its real invariant plane and $MU=UC$, $\operatorname{tr} C=0$. Compress **after** multiplying by $B^{-1}=(\alpha I-\gamma J)/(\alpha^2+\gamma^2)$. With $U^\top JU=jJ_2$, $U^\top AU=aJ_2$, $S_U=U^\top SU$,

$$
S_U+aJ_2=-\frac{\alpha I-\gamma jJ_2}{\alpha^2+\gamma^2}C
\quad\Longrightarrow\quad \alpha\operatorname{tr}S_U=2\gamma ja.
$$

Here $|j|\le1, |a|\le\|A\|_2$. In an eigenbasis of $S$, the trace is a weighted sum with weights in $[0,1]$ totaling two, hence at least $\lambda_1+\lambda_2$. Continuity proves the bound. Equality is attained by isolating the two lowest-stiffness directions as a $J$ pair with full skew there. For a specified matrix use the first actual imaginary root of $\det(K+i\nu B^{-1})=0$ on the ray, $\nu\ne0$. Compression alone need not produce an invariant plane.

**Minimal product failures of equality.** In four dimensions set $J=J_2\oplus J_2$, $S=\mathrm{diag}(1,2,3,5)$, $A=0_2\oplus J_2$. The robust number is $3/2$, the actual wall is $4$. An orthogonal mixing $2^{-1/2}\left(\begin{smallmatrix}I&I\\-I&I\end{smallmatrix}\right)$ commuting with $J$ makes it coupled without changing either number. With $S=I$ and $A=\left(\begin{smallmatrix}0&D\\-D&0\end{smallmatrix}\right)$, $D=\mathrm{diag}(1,-1)$, $JA=-AJ$ makes $JA$ skew, so $\mathrm{sym}(BK)=\alpha I$ for all $\gamma$ despite a finite bound of 1. Append any stiffer uncoupled spins for $C>2$.

**Bifurcation versus linear threshold.** The linear system at the wall can simply be a center. A genuine example on the north chart is $s=(u,z)$, $r=\|u\|$, $z=\sqrt{1-r^2}$, $H=(-(1+2r^2)u-J_2u,0)$, $\alpha=1$. Then $\dot r=zr[\gamma-(1+2r^2)z]$ and $\dot\theta=-1-\gamma(1+2r^2)z$. At $\gamma=1$ the cubic radial term is $-3r^3/2$, producing a stable small cycle for $\gamma>1$. Thus one diagonal token can genuinely bifurcate.

**Numerical scope.** With $H=(-Ku,0)$ and the $(1,4,1)$ block, the frozen-field step at north has derivative $I+hM$. At $h=.02$ its determinant at the continuous wall is $1.0145$, already expansive. The discrete complex-pair boundary solves $\operatorname{tr}M+h\det M=0$ while the roots are complex. The verifier compares this derivative and 160 nonlinear steps at three ratios against an independent complex two-spinor Pauli lift on $S^3$, max error $2.0\cdot10^{-15}$. This is a **Hopf projection** to $S^2$. An unconstrained $T S^3$ has dimension three and cannot carry $J^2=-I$. Its phase direction must be handled separately.

## A2 · Cancellation and the sign of the adjoint

I 41–43 states

$$
\int_0^\infty (\alpha I+\gamma J)e^{-\tau(\mathcal K^*)^\top(\alpha I+\gamma J)}\,d\tau
=\big((\mathcal K^*)^\top\big)^{-1}.
$$

Put $L=(K^*)^\top$, $Z=LB$. Since $\partial_t e^{-tZ}=-Ze^{-tZ}$, the truncated integral $Q_T$ satisfies $LQ_T=I-e^{-TZ}$. If $Z$ is positive stable, Jordan polynomials times decaying exponentials vanish and $Q_T=L^{-1}(I-e^{-TZ})$. Conversely, for invertible $B$ test the integral on each complex eigenvector of $Z$. A scalar integral of $e^{-\lambda t}$ converges iff $\Re\lambda>0$. This proves necessity and sufficiency, including defective matrices. A null vector of $Z$ gives linear growth, a nonzero imaginary eigenvalue persistent oscillation and a negative real part exponential growth. No ordinary inverse follows from a projected or regularized integral. For symmetric positive definite $K$, similarity to $K^{1/2}BK^{1/2}$ proves positive stability.

**Which integral is needed?** For $\dot s=B f(s,\theta)$, $D_s f=-K$, $f_\theta=G$, the forward sensitivity solves $\dot X=-BKX+BG$. Its transpose response is

$$
G^\top B^\top\int_0^T e^{-tK^\top B^\top}\,dt
=G^\top K^{-\top}(I-e^{-TK^\top B^\top}).
$$

The written integral uses the opposite sign unless $J$ is already the backward generator. With $K=I+J$, $\alpha=1,\gamma=1$, $BK=2J$ is at the wall but $K^\top B=2I$. At $\gamma=-1$ the forward system decays and the printed integral oscillates. The true adjoint converges exactly when the forward linearization is Hurwitz. For the same isolated root, invertible $K$ and $f$ independent of the rates, implicit differentiation gives $X_*=K^{-1}G$ even without dynamic stability. The effective adjoint is rate independent. The raw multiplier $(BK)^{-\top}g$, chosen basin, finite unroll and a rate-dependent equilibrium can all change. A matrix-free solve can avoid storing depth history. Iterations, conditioning and Krylov storage still matter.

**FP64 test.** Define $K$ block lower triangular. Its upper block is $1000$ times the first $2\times2$ input minor of head 0 of the champion's Stage 2A $W_q^\top W_k$ (see [decoded values](s7_weights.txt)). The lower diagonal is $\left(\begin{smallmatrix}1&-.15\\.15&5\end{smallmatrix}\right)$ and the lower off-diagonal $\left(\begin{smallmatrix}.8&-.4\\.3&.75\end{smallmatrix}\right)$. This is a constructed proxy. The full catcher has a different Jacobian. All signs tested are stable. The first block sets the dangerous positive threshold at about 3.51. The solver sums both the matrix exponential and its integral by Taylor series per $1/8$ tick and accumulates to 150. Settling is the tick after the last relative Frobenius error above $10^{-8}$, against zero for the forward propagator (divide by $\|I\|_F$) and against $K^{-\top}$ for both responses. At $g=\gamma/\alpha=+3.25$ the true adjoint needs 39.75 units while the printed integral needs 5.375. At $-2$ the forward and adjoint need 5.625 and 5.5. The final maximum relative error is $1.14\cdot10^{-15}$ or less. These are dynamical time units.


## A3 · The antipodal plateau

I 44–46 proposes

$$
\mathcal R_+(\mathbf s,\mathbf H):=\|\mathbf s\times\mathbf H\|^2+
[\max(0,-\mathbf s\cdot\mathbf H)]^2.
$$

For fixed $H\ne0$, $t=s^\top H$, $h=\|H\|$ and unit $s$, use the Gram determinant for the squared cross product in any dimension. Then

$$
R_0=h^2-t^2,\qquad R_+=h^2-(t_+)^2,\qquad
\nabla_S R_+=-2t_+P_sH .
$$

Only $+\hat H$ has zero $R_+$, while both poles have zero $R_0$. Yet **every point with $t<0$ is stationary**, e.g. $s=(4/5,0,-3/5), H=e_3$. Off the sphere the original expression is $h^2\|s\|^2-t_+^2$ with gradient $2h^2s-2t_+H$. The normal part cannot rotate a unit spin. The gradient is Lipschitz (ambient Jacobian norm at most $2h^2$ on both pieces, continuous matching). The intrinsic gradient is Lipschitz on the compact sphere. Jointly in $s,H$ the original function is locally $C^{1,1}$, without a field-independent global bound.

For $t>0$ the intrinsic Hessian is $2t^2I_T-2(P_sH)(P_sH)^\top$ since $\nabla^2_S t=-tI_T$. At the positive pole it is $2h^2I_T$. On the negative side it vanishes. At the equator the limiting normal-to-equator eigenvalues are $-2h^2$ and $0$, so there is no two-sided Hessian. For $H=0$ all points minimize. If $H=H(s)$, include $DH$ and discard uniqueness in general, e.g. $H(s)=s$.

**Separation of experiments.** Each sphere gets 96 isotropic starts, eight $10^{-5}$-near-antipodes and the exact antipode. With fixed $H=e_D$, the same positive Möbius flow with $b=H/8$ is monitored under both stops ($10^{-8}$, no early truncation). Wrong stops drop **9 → 0**. The exact antipode still cannot move. Here the $S^3$ experiment uses the ambient Gram residual on four-vectors, independently of the Pauli lift in A1. In a separate loss-descent experiment, tangent Cayley steps of size 0.2 with roundoff renormalization give the following counts and mean chordal drift $\|s_{128}-s_{16}\|$.

| Sphere | Wrong hemisphere at 128, $R_0/R_+/(1-t)$ | Drift, same order | Unchanged flow drift |
|---|---|---|---|
| $S^2$ | 51 / 51 / 1 | .004283 / .002977 / .2214 | .1898 |
| $S^3$ | 56 / 56 / 1 | .007466 / .005320 / .2286 | .1933 |

Low drift can reward a motionless wrong state. For the supplied SpinorFlow penalty $\lambda_{\rm eq}(R_0+\mu^{-1}\|v_K\|^2)$, $v_K=0$ preserves the counterexample. Use a positive-alignment stop with a field floor, report antipode timeouts, and test a smooth alignment tilt as a separate training arm. Even $1-t$ needs a tie-break at the exact antipode. This does not reproduce I's 4.7× downstream result. P Prop. 6 concerns curvature along a fitted amplitude curve. An $O(\epsilon^2)$ state mismatch can itself change the quadratic loss coefficient if the transverse gradient is nonzero.

## A4 · Geometry, halving and ordered memory

### Frozen field

P (3.1), (3.3)–(3.6) in vector notation, with $c_a=a\Delta t/2$,

$$
r=\frac{c_\omega b}{\sqrt{1+(c_\omega/u_{\max})^2\|b\|^2}},\quad
p=\frac{c_{\gamma_{\rm P}} b}{\sqrt{1+(c_{\gamma_{\rm P}}/v_{\max})^2\|b\|^2}},\quad
p_0=1+\tfrac14\|p\|^2,\quad u=p/p_0,
$$

$$
x=R(r)s=s+\frac{2(r\times s+r\times(r\times s))}{1+\|r\|^2},\qquad
s'=\frac{(p_0^2-\|p\|^2)x+2(p^\top x+p_0)p}{p_0^2+\|p\|^2+2p_0p^\top x}
=\frac{(1-\|u\|^2)x+2(1+u^\top x)u}{1+2u^\top x+\|u\|^2}.
$$

For even $D$, $J=\bigoplus J_2$, $q=b^\top b$,

$$
\Omega_\varepsilon=(qJ+b(Jb)^\top-(Jb)b^\top)/\sqrt{q+\varepsilon^2},\quad
A=c_\omega\Omega_\varepsilon,\quad
R s=s+2(As+A^2s)/(1+c_\omega^2q^2/(q+\varepsilon^2)).
$$

The numerator of $\Omega$ annihilates $b,Jb$ and is $qJ$ on their orthogonal complement. Thus $A^3=-c_\omega^2q^2 A/(q+\varepsilon^2)$. Multiplying by $I-A$ proves $R=(I-A)^{-1}(I+A)$, orthogonal with determinant one by skewness and continuity. These are linear-work structured rotations. An arbitrary dense rotation has no such work guarantee. For $D=3$ **substitute** $A=[r]_\times$ and use $A^3=-\|r\|^2A$. There is no odd-dimensional instance of the even-dimensional $J$. The derivative at zero is $\omega b\times s+\gamma_{\rm P}P_sb$ as in P (B.3). The finite step integrates modified angles.

For normalized numerator $N$ and denominator $d$, expansion gives

$$
\|N\|^2-d^2=(1-\|u\|^2)^2(\|x\|^2-1).
$$

Hence exact unit norm and $d\ge(1-\|u\|)^2$ for $\|u\|<1$. The unnormalized lower bound is $(1-\|p\|/2)^4$ for $\|p\|<2$. On the sphere $M_u(x)=u+(1-\|u\|^2)(x+u)/\|x+u\|^2$. Differentiating gives a Householder reflection times $(1-\|u\|^2)/d$. For $\|u\|\le .40$ the denominator lies in $[.36,1.96]$, the tangent scale in $[3/7,7/3]$, and the maximum cross-sphere ratio is $49/9$. Each local condition number is one. A varying field adds a chain-rule term. P 1975–2014 also gives $u=.40\tanh(\gamma_{\rm P}\Delta t\|F\|/.80)\hat F$ (zero by continuity). This and (3.1) agree through second order only. **Zero output square roots** applies to the rational state map with supplied coordinates.

The boost multiplies $\tan(\theta/2)$ by $(1-\|u\|)/(1+\|u\|)$ about its axis. It commutes with rotations fixing the axis. The rotation angle $2\arctan\|r\|$ and rapidity $2\operatorname{atanh}\|u\|$ match their linear rates through quadratic order. With frozen commuting fields this gives local error $O(\Delta t^3)$ and global order two. For noncommuting fields use a symmetric split. Freezing a changing field at the start generally loses an order.

**Benchmark.** The R4 table reports endpoint error and maximum squared-norm defect without renormalization. Start $(.8,0,.6)$, $H=e_3,\omega=.8,\gamma_{\rm P}=1,T=1$. The exact orbit is $(\cos(.8t)\operatorname{sech} a,\sin(.8t)\operatorname{sech} a,\tanh a)$, $a=t+\log2$. Use the tanh boost and unsaturated axial Cayley, tangent Cayley $[(1-\|v\|^2/4)s+v]/(1+\|v\|^2/4)$ with $v=\Delta t\,\dot s$, and H's frozen angular-velocity step below. Observed orders 2, 1, 1. **BAOAB** is a kinetic integrator. Its own zero-temperature benchmark uses half projected kicks, half exact geodesic drifts, full drag $v\gets e^{-\Delta t}v$, then reverse halves. On the invariant meridian $\theta''=-\sin\theta-\theta'$, $\theta'(0)=.3$. Its reference is 4096-step RK4, observed order two. Comparing absolute errors across those two ODEs would be misleading. I 73 names OBABO.

### Halving

I 52–54 gives

$$
\mathbf b_{1/2}=\frac{\mathbf b}{1+\sqrt{1-\|\mathbf b\|^2}},\qquad
\mathbf r_{1/2}=\frac{\mathbf r}{1+\sqrt{1+\|\mathbf r\|^2}} .
$$

Here $\mathbf b=u$, **not** P's raw field or unnormalized $p$. Double a collinear translation coordinate $x$ by $2x/(1+x^2)$ and a rotation coordinate $y$ by $2y/(1-y^2)$. Solving for the principal halves yields the display. Inside the unit ball the same boost is left addition $[(1+2u^\top s+\|s\|^2)u+(1-\|u\|^2)s]/[1+2u^\top s+\|u\|^2\|s\|^2]$. Substitution gives the same doubling law. For $u=3e_3/5,r=3e_3/4$ both halves are $e_3/3$. The verifier checks boundary and interior. Taking $r$ along $e_1$ instead, starting at $e_1$, the second half rotates the newly created vertical component off the full-step meridian. Recomputing saturated generators at half the time also generally fails.

Per 3-vector use 3 multiplies + 2 adds for norm squared, 2 adds/subtracts, a square root, a reciprocal and 3 scales. Counting each as one gives 12 **per vector**, 24 for both. With both squared norms cached it is 14 including roots, or 12 if roots are excluded. There is no hardware-independent 12-operation cost. For the normalized boost itself, computing both dot products costs $4D-2$ scalar operations and combining two scaled vectors costs $3D$ more, plus constant scalar work including the reciprocal.

### Quaternion delta rule

I 15 gives $\mathcal A_t\in\mathbb H^{d_v\times d_k}$, $\beta_t\in[0,2]$, $V_t=U_{\mathrm{Cay}}(\frac14 b_t\mathbf r_t)$, $d=16,C=32$. It gives no complete update, event gate, decay placement or chunk equations. The following **testable reconstruction** uses an exogenous unit rotor, real $0\le\rho\le1$, column key $k^*k=1$, value $y$ and quaternion conjugate transpose $*$.

$$
P=\rho V X,\quad X'=P+\beta(y-Pk)k^*=LXR+D,\qquad
L=\rho V,\ R=I-\beta kk^*,\ D=\beta yk^* .
$$

The projector squares to itself. $R$ is identity off the key and scales the key by $1-\beta$. Thus $\beta=1$ overwrites, $2$ reflects the homogeneous state and $\|R\|_2\le1$. Without normalization even $k=2,\beta=1$ gives multiplier $-3$. For chronological segments,

$$
(L_1,R_1,D_1)\star(L_2,R_2,D_2)=
(L_2L_1,R_1R_2,L_2D_1R_2+D_2).
$$

Expanding three segments gives the identical bias $L_3L_2D_1R_2R_3+L_3D_2R_3+D_3$ in both associations. Commuting factors fails ($ij=k,\ ji=-k$). Compact WY follows by multiplying $I-WY^*$ on the right by $I-\beta kk^*$, appending $\beta(k-W(Y^*k))$ to $W$ and $k$ to $Y$. The verifier compares all doubling prefixes to serial evaluation and compact products to balanced reductions, including a full $16\times16$ chunk. State-dependent gates require an independent way to compute the coefficients first.

**Error and work.** If $\epsilon_i$ bounds the local Frobenius defect of a computed step at its computed input, then $e_t\le e_0\prod\rho_j+\sum_{i\le t}\epsilon_i\prod_{j>i}\rho_j$. This also holds for chunk defects with products of decays. For unit decay the worst bound is linear in depth. For local rounding, a length-$d$ Hamilton dot has componentwise absolute error bounded by $\gamma_{4d}\sum |a_\ell b_m|$ over that component's scalar products, $\gamma_n=nu/(1-nu)$ with unit roundoff $u$, no under/overflow and ordinary sequential sums. For tree nodes propagate defects through the same composition using submultiplicativity, e.g. $\|\Delta(R_1R_2)\|\le e_1+e_2+e_1e_2+\epsilon_{\rm mul}$ for exact contractions. No universal overflow or relative accuracy guarantee follows from nonpositive decay exponents.

With quaternion multiply 28 real operations and add 4, square width $d$, precomputed $L$, the direct rank-one step costs $92d^2+4d$ (23,616 at 16). A dense summary merge costs $64d^3+24d^2+28$ (268,316). An explicit compact append after $r$ keys costs $(64d-4)r+4d$ for the right factor alone. Fixed-width sequential decode memory is constant in sequence length. Prefix outputs and training buffers scale with length unless recomputed. No performance or BPB result can be inferred from associativity.

## A5 · Causal coupling

I 40 is correct for **fixed diagonal blocks**. For a finite sequence with $K_{ij}=0$ for $j>i$ and token-local $B$, $\det(zI+BK)=\prod_t\det(zI+B_tK_{tt})$. Lower entries cannot create new linear eigenvalues. If $K$ itself is strictly lower with zero diagonal, the generator is nilpotent rather than asymptotically stable. A single diagonal channel block from A1 can bifurcate. With symmetric positive definite diagonal blocks and positive damping no diagonal pair crosses. The example $M=\left(\begin{smallmatrix}-1&0\\-10&-1\end{smallmatrix}\right)$ gives $e^{tM}=e^{-t}\left(\begin{smallmatrix}1&0\\-10t&1\end{smallmatrix}\right)$ and transient gain at least $10/e$. Changing a causal upstream pin can change downstream $h_i$, the operating point and thus the diagonal itself. Freezing a pin removes its own derivative only. Local symmetry says nothing about global cycles for arbitrary nonlinear fields, delay lines or feedback.


## B1 · What peeling can identify

R 327–337, 348–404 and 411–465 distinguish three tests. Replace an entire block by an equivariant Gaussian draw scaled to its Frobenius norm. Then keep singular outliers and replace the rest by orthogonalized noise or zero, independently permuting one hidden factor's rows. Finally freeze the proposed reservoir, refit everything allowed under the same byte cap and require **both** held-out loss and unbiased downstream performance. Three draws are a diagnostic. They give no exact expectation. A fixed-seed matrix requires a seed, scale and generation convention.

**Identification criterion.** In a fixed linear dictionary, vectorize $W=D\theta+e$ and let $P$ be the linear observation operator. Least squares uniquely recovers the planted coefficients iff $PD$ has full column rank and $(PD)^\top Pe=0$. The normal equations give the exact error $(PD)^\dagger Pe$ at full rank. A nondegenerate continuous Gaussian perturbation in the observed dictionary directions hits zero projection with probability zero. Mean-zero noise gives unbiased estimates under a fixed design. If the dictionary is also discovered, require uniqueness across admissible dictionaries modulo symmetries. For signal and residual classes $\mathcal S,\mathcal E$ this means $P(S-S'+E-E')=0$ must imply $S=S'$. Full-support residuals generally destroy that property. A discrete shared tick alone does not establish a unique continuum equation, e.g. rotation frequencies differing by $2\pi/\Delta t$ give identical ticks.

**Interventions answer different questions.** For a fixed linear readout $C$, input second moment $\Sigma$ and exactly fit teacher $CWx$, squared replacement risk is

$$
\|C(W'-W)\Sigma^{1/2}\|_F^2.
$$

It vanishes precisely when the intervention is invisible on the observed subspace. For $m\times n$ isotropic norm-matched $W'$ the expected value is $\|CW\Sigma^{1/2}\|_F^2+\|W\|_F^2\|C\|_F^2\operatorname{tr}\Sigma/(mn)$. A particular row swap instead tests $C(\Pi-I)W\Sigma^{1/2}$. These formulas give exact threshold decisions for this model. With nonzero initial error include twice the inner product with the original error. No general intervention hierarchy follows.

* **Smallest nontrivial permutation**, two rows and one input $x=1$. Set $W=(1,-1)^\top$. With $C=(1,1)$ swapping costs zero, independent norm-matched replacement costs 2 in expectation. With $C=(1,-1)$ the swap costs 16, replacement 6. At tolerance 8 only replacement passes in the latter case. Even a uniform permutation including identity has mean 8, so tolerance 7 separates the means. At zero tolerance, an exactly fit linear teacher and a full-support matched sphere preclude the reverse discrepancy in expectation. The finite-seed criterion is weaker.
* **Exact invariance.** $(\Pi W)^\top\Pi W=W^\top W$ and entry and row-norm multisets agree. With a fixed readout a fortunate i.i.d. draw can have $\Delta L(\Pi)>0$. For two i.i.d. continuous rows, read the first against zero and swap. Loss rises with probability $1/2$. This refutes the inference of learned structure from the sign alone. Permuting all coupled coordinates consistently is a change of basis and should cost zero.
* **Refitting.** A full linear readout can realize target $T$ through frozen $G$ on whitened inputs iff $\mathrm{row}(T)\subseteq\mathrm{row}(G)$. The optimum is $TG^\dagger$ and squared residual $\|T(I-G^\dagger G)\|_F^2$. Test 1 can imply an optimal loss bound if the same loss is optimized and the old readout remains feasible. It says nothing about a second metric. Example with scalar $W=1$, matched sign replacement, a fixed predictor $Wx$ and no free correction, validation only at $x=0$, downstream sign at $x=1$. Test 1 passes exactly and accuracy falls from 1 to $1/2$ in expectation. R's claimed implication to its two-metric Test 3 fails.

**Audit of R's MP paradox proof.** The Gaussian coupling $W_d^\top=-\lambda W_u+\sqrt{1-\lambda^2}Z$ preserves Gaussian marginals and creates real paired dependence. This establishes a blind spot. It does not make the finite outlier count zero almost surely. Gaussian draws have positive probability in any open neighborhood of a sufficiently spiked matrix. A calibrated 99th percentile still admits exceedances. For

$$
h(x)=W_d[(c_1 W_gx+c_2(W_gx)^{\odot2})\odot(W_ux)]
$$

the isolated aligned quartic has radial power $-\sum_i\lambda_i c_{2,i}g_i^2u_i^2\le0$ for nonnegative products. Strictness requires that some positive-weight product is nonzero in every nonzero direction. The proof drops the sign-indefinite cubic radial term. In one dimension $W_g=W_u=1,W_d=-1,c_1=c_2=1,x=-1/2$ gives $xh(x)=1/16>0$. Swapping $W_g$ alone also leaves the $u,d$ pairing and a nonpositive aligned quartic. For fixed square aspect and true limiting MP spectra scaled to unit mean squared singular value, an arbitrary spike factor $\kappa$ is impossible. Each top singular value tends to 2. At most $1/(2\pi)+o(1)$ of each singular spectrum lies below $1/4$ by the quarter-circle density bound $2/\pi$. Their good right subspaces intersect in at least $(1-1/\pi-o(1))d$ dimensions. Pull that intersection back through $W_u^\top$ on its good left space. On the pullback $W_gW_u^\top$ gains at least $1/16$. Hence its empirical MP edge $2\|W_gW_u^\top\|_F/\sqrt d$ stays bounded below and its top singular value is at most $4+o(1)$. The product is also generally outside the i.i.d. MP null. R's construction does not prove its universal claim.

**Controlled test.** Eight north-pole tangent pairs in a periodic ring. The teacher is

$$
T=-(I+.7J)(3I+.4C+.75\,\mathbf1\mathbf1^\top/16+.6e_1e_1^\top),
$$

where $C_{i,i+1}=J_2$ and the reverse block is its transpose. Observe $T$ plus i.i.d. $N(0,.015^2)$ entries. Four-atom least squares gives coefficient error .01353. Projecting the noise orthogonal to the dictionary gives $5.47\cdot10^{-16}$. The latter noise is conditioned. The verifier also recovers $(3,2)$ exactly for $D=(I,J_2)$ with residual $\mathrm{diag}(1,-1)$.

R4 reports $s_1/[\sigma(\sqrt m+\sqrt n)]$, $\sigma=\|W\|_F/\sqrt{mn}$, entry KS against standard Gaussian, and count above a finite-size edge calibrated from 200 independently RMS-scaled 16-square Gaussian matrices (198th order statistic). Jacobi eigenpairs of $W^\top W$ are checked by residual. The response loss is squared Frobenius error divided by squared teacher norm, equivalent to population relative MSE on isotropic inputs. The symmetry group for the free matrix is trivial. Seeds 101, 202, 303 drive matched Gaussian swaps, row shuffles, and scaled partial isometries between random orthonormal bases of the left/right tail spaces. `zero` deletes the tail. All intervention columns are means **relative to the original loss**, in additive units.

* With illustrative tolerance $10^{-4}$ the fitted residual survives both randomizations. Leaving out $.2$ times the rank-one atom fails both. Retaining the detected outlier greatly reduces the bulk-swap cost. No singular-vector threshold recovers the exact planted coefficients.
* Signed Pareto(1.4) noise matched to the Gaussian realization's norm has two outliers but essentially no full-swap cost against the clean teacher. The rank-one last-column perturbation is invisible to a column-masking readout. Row shuffling costs zero, Gaussian replacement costs .025.
* The orthogonal and paired Gaussian controls evaluate $A^\top W$ against $A^\top A$ at $W=A$. Both have zero MP99 outliers yet both swaps cost order one. In a separate full-budget identity task, retraining the linear return map on coordinate probes after freezing a square Gaussian encoder gives max relative held-out error $2.37\cdot10^{-14}$ or less and zero sign changes on 768 coordinates. Under a width-eight bottleneck the population projection loss is .5062. This is a synthetic Test 3 analogue. No Hex retraining, Elo match or information-theoretic capacity claim follows. R's Strip 3B description also changes ranks, features and width constraints alongside freezing, so its reported deficit does not isolate the freeze alone.

## B2 · From the monograph to deployed S7

### Exchange and flow

M 203–211 gives

$$
\partial_t S_i^{(a)}=\omega_a B_i^{(a)}\times S_i^{(a)}
-\gamma_a S_i^{(a)}\times(S_i^{(a)}\times B_i^{(a)}),\qquad B=-\partial_S\mathcal H,
$$

$$
\mathcal H_{\rm loc}=-\tfrac12\sum_{ijab}S_i^{(a)\top}
\big(J_{ab}(\delta)I+\Gamma_{ab}(\delta)+[D_{ab}(\delta)]_\times\big)S_j^{(b)} .
$$

Add the stated LSE and onsite terms. The paired bond condition is $W_{ji}=W_{ij}^\top$ including the channel labels. Differentiating the two halves gives $B_i=\sum_jW_{ij}S_j$ for the local part, counting a pinned boundary once. Thus a skew spin block can be globally reciprocal. Only the symmetric part of a full unconstrained weight array differentiates through a quadratic energy. Since $B\cdot(B\times S)=0$, $\dot{\mathcal H}=-\sum\gamma_a\|S_i^{(a)}\times B_i^{(a)}\|^2$. Energy decreases under positive damping. The conservative adjective describes the field.

* H `src/pdec_v3_ref.h:44–46,592–615,640–679` uses six half-displacements and transposed reverse weights, a symmetric site matrix, pin and signed four-branch tanh projected back by transposes (a log-cosh potential). `pdec_v6_irrep_pack.h:9` confirms **12 directed neighbors**, versus M's “18-bond 2-ring”. The six straight distance-two offsets are absent from this Stage-1 exchange.
* `pdec_v4_loader.h:105–143,193–217`, `s7_train_pde.cu:176–216` and `pdec_s7_fused.cu:2215–2230` place a skew block between pp/mp and pm/mm for ring 1, pp/mm and pm/mp for bridges. The same skew coefficient occurs on forward offsets $(0,1),(1,0)$ or $(2,-1),(1,-2)$. In $(x,y)=(c+r/2,\sqrt3r/2)$ their first moments are $(3/2,\sqrt3/2)$ and $(-3/2,3\sqrt3/2)$, exactly $30^\circ,120^\circ$ modulo sign. This is an imposed **spatial** lock. It does not fix every internal three-vector or establish spontaneous emergence or an energy fraction. The decoded champion has only two of six pairs with $|\omega/\gamma|>1$. M's earlier 50/50 observation concerns a different checkpoint.
* `pdec_s7_fused.cu:1659–1676,2264–72,2430–32` and `pdec_v3_ref.h:681–699` set $o=\Delta t(\omega B+\gamma s\times B)$ and apply $[(1-\|o\|^2/4)s+o\times s+(o^\top s)o/2]/(1+\|o\|^2/4)$. This is $R(o/2)s$, preserving length. At $\omega=0,\gamma=1,\Delta t=4,B=e_3,s=(3/5,0,4/5)$ the vertical coordinate falls to $136/305$, so $-B\cdot s$ increases. The continuous Lyapunov proof does not certify this step.

### Catcher, bias and stabilizer

M 257–265 gives $X^{(t+1)}=(1-\boldsymbol\eta)\odot X^{(t)}+\boldsymbol\eta\odot U_{\rm stem}(S^*)+\Delta\mathbf t_c\odot F(X^{(t)})$. In `pdec_v3_fast.h:6999–7016` and `pdec_s7_fused.cu:692–718,843,1084,1466–83,2474–86`, the tick is more specifically

$$
F(X,u)=R_{\rm MLP}\circ R_{\rm attention}\circ R_{\rm local}((I-E)X+Eu).
$$

Each $R$ is a residual update with its own normalized input. $E=\mathrm{diag}(.20+.65\,\mathrm{sigmoid}(e))$, $d_c=1.25\,\mathrm{sigmoid}(d)$, and the final scale is $.85\tanh(d_c\ell_2/.85)$. Cold first tether can be skipped when $X=u$. Its Jacobian is the ordered product of the three residual Jacobians times $I-E$. Never infer a Lipschitz bound from $\eta$ alone.

M (s2_yuk) and `pdec_s7_fused.cu:2465,2554–83` use

$$
G_h(r,\theta)=b_h e^{-r/\xi_h}\cos(2(\theta-\theta_h^\star)).
$$

Two amplitudes and two $\xi=\mathrm{softplus}(\xi_{\rm raw})+.25$ per stage. Angles $(150^\circ,90^\circ),(60^\circ,0^\circ)$ are paired modulo $180^\circ$. Zero displacement gives zero. The lookup multiplies by $\log_2 e$ for base-two exponentiation. A transpose sends $\theta\to60^\circ-\theta$, exchanging partners, and inversion leaves the double angle invariant. All 441 offsets per pair pass. This is a screened angular bias. No inverse PDE or boundary conditions have been specified that would establish a Green's function. Decoded champion ranges are $(5.00474,5.15975)$ and $(7.14554,4.39872)$.

M 1019–21 gives, per homogeneous mode $g=w_g^\top x,u=w_u^\top x$,

$$
\Phi=\frac{\sqrt{1+\alpha\kappa g^2u^2}-1}{2\alpha},\qquad
-\nabla\Phi=-\frac{\kappa gu(u w_g+g w_u)}{2\sqrt{1+\alpha\kappa g^2u^2}}.
$$

Differentiation yields the display, symmetric Hessian and $-x^\top\nabla\Phi=-\kappa(gu)^2/\sqrt{1+\alpha\kappa(gu)^2}\le0$. With $\alpha=.05$ and softplus $\kappa$, `s7_train_catcher.cu:1229–50,1313–34` and `pdec_s7_fused.cu:2619–58` form the two parity branches $g_\pm,u_\pm$, use $-\kappa/4$ per branch, sum/difference and return through tied transposes. This corresponds to **averaging** the two displayed potentials. The backward denominator factor is $-w^3/2$ for $w=(1+\alpha\kappa g^2u^2)^{-1/2}$. The adjacent $(c_1g+c_2g^2)u$ router and signed residual scales do not inherit symmetry.

Huber bounds the scalar coefficient of $\nabla(gu)$, not the full step. At $x=(0,L),g=x_1,u=x_2$ the curvature in $x_1$ is $\kappa L^2/2$ without limit. At $(1,1)$ along $(1,-1)$ the product becomes $1-t^2$ so curvature is negative. The potential is nonconvex. Even for a positive curvature eigenvalue $\lambda$, explicit descent needs $0<h\lambda<2$ for strict decay of that linear mode.


### ExactXAXB and direct CPU falsification

M 1314–21 states

$$
T(X_A,X_B;u)=\big(F_A(X_A,u),\,F_B(X_B,F_A(X_A,u))\big),\quad
J_T=\begin{pmatrix}J_A&0\\J_{BA}&J_B\end{pmatrix},\quad
\mathrm{sp}(J_T)=\mathrm{sp}(J_A)\cup\mathrm{sp}(J_B).
$$

Here $J_{BA}=(D_2F_B)J_A$. Both CPU `pdec_v3_fast.h:4028–79,6967–7004` and fused `pdec_s7_fused.cu:1861–72,1946–92` separate parent A and B, with transpose/sign mapping when needed. The state has $(36+112+112)\cdot121=31,460$ scalars. Cold starts use the stem then the A output, four ticks each. Warm starts use each matching parent and the newly updated A as B anchor. For multiple ticks differentiate the stage compositions. The $k_c=1$ bypass uses the stem as anchor and omits A updates. Do not apply the two-positive-tick result there.

**Exact conditions.** For a fixed linear map, decay of all errors is equivalent to $\max(\rho(J_A),\rho(J_B))<1$. For a smooth nonlinear map at a fixed point this gives local exponential attraction, with the unit-circle case undecided by linearization. Strict Euclidean contraction requires $\|J_T\|_2<1$ uniformly with a margin on a convex invariant domain, equivalently $J_T^\top J_T\preceq q^2I$ for some $q<1$. If uniform diagonal block norms are bounded by $a,b<1$ and the lower block by $c$, use $\max(\|x_A\|,\epsilon\|x_B\|)$ with $b+\epsilon c<1$ to get factor $\max(a,b+\epsilon c)$. Pointwise radii alone give no common norm. The exact matrix $\left(\begin{smallmatrix}.8&0\\10&.8\end{smallmatrix}\right)$ has radius .8 and amplifies $e_1$ more than tenfold. Closing the top edge with .01 creates eigenvalue $.8+\sqrt{.1}>1$.

**What 16/16 measured.** M 1911 and H README 115–123 report champion maxima .812/.818. `train_s7_cuda.cu:1325–28` passes the validation array. `s7_train_optim.cu:1829–1919` freezes each anchor at the four-tick exit and computes 25 iterations of

$$
w=\frac{F(x+\delta v,u)-F(x-\delta v,u)}{2\delta},\quad v\gets w/\|w\|,\qquad \delta=.001 .
$$

The last $\|w\|$ is neither an eigenvalue certificate nor a singular-value bound. The separate training hinge in `s7_train_catcher.cu:2125–27,2999–3025` uses .01. Neither assumes a fixed point in the implementation.

**Independent path.** [Adapter](s7_cpu.cpp), [probe](probe_s7.py), [per-board results](s7_probe.txt). Instantiate the unmodified released AVX2 evaluator with the packed model, take `v5_val.s6dt[0:16]` in file order, zero-based. Run 24 PDE ticks and $4+4$ catcher ticks. Hold the spin exactly fixed. For B, initialize A at its three-tick state so the mandatory warm A update reproduces the cold four-tick anchor **bit for bit**, checked for every board. Test that B perturbations cannot feed A. Reproduce the C++ normal starts (777, 908, site-to-channel transpose) and power rule in FP32 with FP64 norms. Also vary the radius, build a twice-reorthogonalized 40-vector Arnoldi subspace at .03, and directly retest a high-gain direction from its sampled actions at three radii. Each tested secant divides output separation by the **actual rounded input separation**. These are finite differences on a deployed map. Ritz values include residuals in the log and carry no rigorous spectral enclosure.

| Packed model / stage | Max gain after 25 at .001 / .03 | Count below .82 at .001 | Max Ritz modulus | Max tested secant | Boards with gain >1 at all three radii | Max relative update after 128 more A+B ticks |
|---|---|---|---|---|---|---|
| Champion A | .789916 / .790684 | 16 | .810819 | .914094 | 0 | $5.88\cdot10^{-7}$ |
| Champion B | .831905 / .829907 | 15 | .831063 | 1.810066 | 8 | $1.05\cdot10^{-6}$ |
| Supervised A | .797691 / .797255 | 16 | .793720 | .933663 | 0 | $5.59\cdot10^{-7}$ |
| Supervised B | 1.133449 / 1.132637 | 10 | 1.132607 | 1.512144 | 10 | .087315 |

Board 7 B misses the champion bound, with Ritz modulus .831063 and projected eigenpair residual .001967. Board 14 B gives secant gains 1.810066, 1.809345, 1.809334 and a four-tick relative update .142499. The supervised outlier is board 13 B. Thus the champion improves settling on this sample, while the exact **16/16** threshold fails to transfer. CUDA training diagnostics and this packed CPU evaluation can differ in arithmetic, quantization and trajectories. The cause of the discrepancy is unresolved. No extrapolation to all warm leaves is justified.

**Cross-checks.** [CPU reference output](cpu_ref.txt) shows zero argmax mismatches out of 68 for each of champion, supervised and S8, and exact parent-copy parity on those fixtures. The upstream symmetry test at `tests/test_symmetry_and_parity.cpp:97–142` compares $C_2$ on ordinary and $\sigma$-transformed inputs. It does not directly establish a full $\sigma$ law. [The reader](inspect_s7.py) confirms 175,841 parameters, 127,390 payload and 129,386 disk bytes in both S7 files. All three weight hashes and the validation and reference binaries match. One unused file, `data/sample_endgames.csv`, hashes to `ad2a6a7c…` in the clean checkout. Converting LF to CRLF in memory reproduces the listed `808a3dc5…`. No raw data was changed.

### Other boundaries in Issue #1

* I 25–29. A product of unit four-vectors has coordinate RMS $1/2$, so max/RMS is at most 2, with equality at coordinate poles. The analogous bound is $\sqrt3$ for unit triples. This gives no quantitative BPB or cross-model ratio.
* I 55. On the curvature $-1$ ball, $\cosh d(0,r)-1=2\|r\|^2/(1-\|r\|^2)$. Multiplying its Euclidean gradient by $(1-\|r\|^2)^2/4$ proves the stated radial gradient. Adding a point to a normalized midpoint is a separate discretization. The Klein derivative has transverse factor $2/(1+\|r\|^2)$ and radial factor $2(1-\|r\|^2)/(1+\|r\|^2)^2$.
* I 59–64. Scaling bounded increments by $1/L$ bounds total path length, which can still exceed $\pi$. This cannot prove learning-rate transfer. Isolated multiplicative decay has half-life $\log(.5)/\log(1-\eta\,\mathrm{wd})$, about 15,403 steps for the given product.
* I 72–73. With $[X_a,X_b]=-\epsilon_{abc}X_c$ and $T_c=X_cF$, antisymmetrizing $\epsilon_{abc}b_b X_aX_c F$ gives $b\cdot T$ for a constant body axis. The expression can vanish. Hamiltonian drift and kicks preserve volume. A frictional OU step with fixed noise has momentum Jacobian $e^{-\zeta h}I$ and determinant $e^{-m\zeta h}$ in $m$ momentum dimensions. A full thermostatted OBABO step therefore need not have determinant one. Empirical task scores in I remain unverified.

## C · Stage 2 after exclusive release of the RTX 3080

**First run.** [stage2_pilot.py](stage2_pilot.py) is a runnable batched solver screen. The [NumPy smoke run](stage2_cpu_smoke.jsonl) used 32 systems, seed 17. In FP64 the slowest forward/adjoint pair took 165 ticks at zero and 55 at $-2$. All 64 paths were still above tolerance at $+3.25$ after 384 ticks. This is a CPU correctness check. **No GPU run was made or scheduled.** The command below is for a subsequent allocation only, after ASTRA-6 has relinquished the device. Use the existing local host guard.

```bash
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1800 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$PWD/stage2_pilot.py" --gpu \
  > stage2_gpu.jsonl
```

The pilot uses 4,096 systems per seed, seeds 17–21, randomized signed arm order, jitter .15 on the lower causal block, $\Delta t=.125$, implicit midpoint, no TF32. It advances the effective adjoint $y'=B^\top(g-K^\top y)$ alongside the forward system. NumPy direct solves provide targets. Track last failure plus one for FP64 $10^{-9}$ and FP32 $10^{-5}$, censor beyond 384, median of nine synchronized recurrent timings after trajectory warmup. The times exclude map setup and trajectory capture. Clear the screen only if a fixed sign chosen on seeds 17–18 has zero censored cases, at least 20% fewer worst-case ticks and lower median time on each of 19–21 versus zero in both precisions. Recheck setup-inclusive cost before any speed claim.

**Proposed integration tests.** The four projects remain unchanged. Keep checkpoint, train tokens, initialization, parameter budget, optimizer, precision and test windows paired across arms. Preserve ablations that fail. Tune on calibration only, seal choices and hashes, then evaluate new disjoint test windows. No target-dependent fitting. Reject any NaN, future-token leakage, exact-task regression, missed tolerance or unexplained CPU/decode mismatch. Use FP32 state and reductions, test reduced precision only after parity. Log latencies, peak allocated bytes, throughput and energy separately from accuracy.

| Priority and local hook | Intervention and controls | Promotion gate |
|---|---|---|
| 1 · SpinorFlow and `Moissanite-Labs/kernels` | Freeze directed pins within a solve. Implement a tangent $K^\top$ VJP and signed $B$ on paired planes. Compare $\gamma=0,\pm2$ only where calibrated margins permit, otherwise halve toward zero. Include the opposite sign and explicit Cayley. Benchmark 32×128 tokens × 16 spins, 16/32/128 depths. Compare gradients with long BPTT and central differences on a tiny FP64 branch. | Require same root, scaled residual and relative gradient error $<10^{-6}$, no negative-alignment stop, and ≥20% lower end-to-end median time to tolerance. Report norm amplification and 8×-depth logits. Keep $R_0+\mu^{-1}\lVert v\rVert^2$, $R_+$ stop only, and an alignment-tilted loss as separate arms. |
| 2 · `holosphere` | [CayleyWoodburyR4](../../holosphere_cdqi_pr/cuda/v6_silisphere/modeling_silisphere_v2.py#L620-L643), [cell exit](../../holosphere_cdqi_pr/cuda/v6_silisphere/modeling_silisphere_v2.py#L811-L823). Reuse $h_{\rm cell}$ as the directional field from $h_{\rm gen}$. Match small-step slope to the current normalized interpolation. Compare disabled, current, tangent Cayley and normalized boost caps .2/.4. Hold rank-four rotation fixed. Test zero-field, both poles and tangent JVPs. | FP64 parity against the same rational step $<10^{-12}$, FP32 squared-norm defect $<10^{-5}$ at 128 steps, paired 8×-depth logit drift lower with no worse held-out NLL. Include full field Jacobian and bytes. |
| 3 · `weft-loom` | [ASTRA-4 Branch.update](../astra04_hybrid_graph_difflr_deconv_gpu/race.py#L85-L125). Compare two tied ticks to untied A→B at matched total parameters, isolated parent states versus B→A feedback, and cold reset. Use causal distance bias only with available geometry. Test a reciprocal DM pair and its reversed sign on Hex-like graph streams, Huber .05 vs 0, equal-cost nonchiral stencil. Preserve clean external Zeeman memory and exact graph lane. | Require smaller warm/cold discrepancy and no NLL or exact-copy regression at 128/256, plus a held-out reserialization test. Report the 99th percentile secant and power gain separately. Remove each added term independently, use row and paired permutations plus norm-matched swaps. |
| 4 · U7 observer and scan kernels | [U7 implementation](../cloud_u7_nextgen_inference/tri_arch_deconv_graph_csp1.py), [ASTRA-6 receiver](../astra06_braid23_lfm3_gpu/receivers.py#L18-L51). Preserve $v=\rho^2p+q,\ \beta=v/(v+r),\ p'=(1-\beta)v,\ m'=\rho(1-\beta)u\otimes m+\beta z$. For exogenous gains this is the scalar-key case. Test left rotors in alternating $i,j$ planes, identity rotor, reversed order, and normalized rank-one erasure at $d=16,C=32$. Compare serial, scan, and M2-only. | Require FP64 scan error $<10^{-12}$ on short fixtures, measure drift through 64K and state bytes. Check $\sup\lvert\rho(1-\beta)\rvert<1$. Do not reuse one observation twice as independent evidence. Require improvements over M2 in teacher KL and blind-pair in NLL on fresh data before promotion. |

**Baseline constraints.** [ASTRA-3](../astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md) reports perfect bare recall on its 256-key probe, without general SpinorFlow dominance. [ASTRA-4](../astra04_hybrid_graph_difflr_deconv_gpu/ASTRA04_REPORT.md) found routing sensitive to serialization and better MSE could worsen NLL. [Door 56](../door56_trap5_cure_rtx3080/DOOR56_TRAP5_CURE_REPORT.md) warns that adding silent channels dilutes RMS gates. [Door 62](../door62_observer_flock_deconv/DOOR62_OBSERVER_FLOCK_REPORT.md#L188-L190) identifies the paired-address and unit-normalized paths. [ASTRA-6](../astra06_braid23_lfm3_gpu/ASTRA06_BRAID23_LFM3_GPU_REPORT.md#L110-L120) reports pooled KL .146780126 for M2 and .175665977 for U7, NLL 4.0318384 for blind-pair and 4.0942377 for U7. Preserve the source grouping and disclose the common-tokenizer sensitivity. These numbers come from the internal reports. Use paired document or board bootstrap intervals and require the upper 95% bound on loss change below zero for a claimed improvement. Do not count seeds as independent corpora.


## Reproduction and receipts

The [main verifier](verify_evaccorp_operators.py) has no file, package, GPU or network dependency. Run the following in this directory. The first three Python commands are the required isolated modes. [run_r4.py](run_r4.py) additionally checks the syntax tree, byte parity and five failing in-memory source edits. Its mutation stderr is captured separately from the three clean modes.

```bash
export CUDA_VISIBLE_DEVICES=""
ulimit -v 2600000
python3 -I -B verify_evaccorp_operators.py
python3 -I -O -B verify_evaccorp_operators.py
python3 -I -B -W error verify_evaccorp_operators.py
python3 -I -B run_r4.py
```

For the additional real-model check, run `bash replay_hex.sh /path/to/HexODE` from this directory. This compiles only CPU C++ in the audit directory. It requires x86 AVX2, F16C, FMA and BMI2, GCC and a NumPy interpreter selected by `PY_NUMPY`. Local versions were GCC 16.2.1 and NumPy 2.5.5. The standalone R4 used Python 3.14.8. CPU numerical results and hashes describe this environment. Re-running can change the resident-memory line in the receipt. The three isolated modes are compared on the same host.

[Input hashes](INPUT_SHA256SUMS) are relative to the raw portal root. [Output hashes](SHA256SUMS) include this report, sources and per-mode receipts. The report's own digest is external to avoid a circular self-hash. Selected SHA-256 values follow.

```text
247ff35302bb66b870503e316df7d87eacf879a91f3991e273536a21dc100533  verify_evaccorp_operators.py
419555c4b202682be196aa0cb3d35ac0d21578078da67cde81724c85b7b86c5b  s7_probe.txt
e040bd18f772dfcd4f9a0242c8708b718a73d9f9b368bde816fa3197d7cd8d99  s7_weights.txt
9152d2e9093353ef18c5e1564b927a54e6d718c4f06f93a1c7fa80bc9ddc7ba0  cpu_ref.txt
cb8f559babfe5872b03a6fc2897fd4c01e83242ab412f4203f0bac395cbbc0fd  stage2_pilot.py
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  r4_mode1.stderr
2116701c0fb5ad3cdffbd0d15b12b20b9fd53eaef18f390151bdf1aa5615bc11  spinor_loop_transformer.txt
8278bf413d6c545357888cc6fcaeb9fbd8428f63d04427bbcba894b5aa955bc4  spinor_issue_1_body.md
606592d45ca86935d8414e4f408206548ec65a97cd877ab66d420aacb0c3dbf9  theory-feedback.md
7731709a4dce2339c0118ed7d228679c1dd6349d547e91cd974a34d64eb5e273  HexODE/paper/hex_chiral_pde_complete_monograph.tex
0ec62f7d7a7b7b8d60bedf3e4962d8f9cb203db013d2837c6d736a87b367b786  HexODE/paper/prng_peeling_algorithm.tex
```

**Three-mode receipt** with byte counts in stdout, stderr order and SHA-256 of stdout. The peak below is for the verifier children only.

```text
-I -B rc 0 bytes 2295 0 b7038b52e380ca99667807607fe3a7d4a6862e55dfccc43f55240d4c8d132d03
-I -O -B rc 0 bytes 2295 0 b7038b52e380ca99667807607fe3a7d4a6862e55dfccc43f55240d4c8d132d03
-I -B -W error rc 0 bytes 2295 0 b7038b52e380ca99667807607fe3a7d4a6862e55dfccc43f55240d4c8d132d03
max verifier RSS KiB 24264
mutation 2D wall rc 1 ArithmeticError: 2D wall
mutation cancellation algebra rc 1 ArithmeticError: cancellation algebra
mutation sphere rc 1 ArithmeticError: sphere
mutation affine associativity rc 1 ArithmeticError: affine associativity
mutation antipodes rc 1 ArithmeticError: antipodes
R4 PASS
```

**Byte-identical verifier output** across the three modes

```text
Q wall=5/2 det=145/4; 4D (bound,wall)=(3/2,4),(1,infinity); causal charpoly OK
Q norm/inverse D=2,3,4,8,16,64; ex2=(0,9,40)/41; S2/H3 dyadic, Hex Cayley, plateau OK
FP wall S2/S3 max derivative/norm/path error=1.998e-15; det(step@wall)=1.014500
FP S7-proxy g  forward  true-adjoint  written-integral (last >1e-8 + tick, horizon 150)
+0.00   17.750   18.375   18.375
+2.00    7.375    7.000    5.500
-2.00    5.625    5.500    7.000
+3.25   42.500   39.750    5.375
-3.25    5.375    5.375   39.750
FP stable max final relative error=1.132e-15; singular, center, unstable tails persist
FP gyro, boost inverse, dyadic max=1.491e-15
FP T=1 endpoint / max |norm^2-1|: Mobius, tangent, Hex, BAOAB (kinetic reference)
8 2.434e-03/8.9e-16 3.093e-02/4.4e-16 2.351e-02/4.4e-16 4.911e-04/6.7e-16
16 6.104e-04/1.1e-15 1.511e-02/6.7e-16 1.164e-02/2.2e-16 1.224e-04/8.9e-16
32 1.527e-04/2.2e-15 7.471e-03/1.3e-15 5.795e-03/4.4e-16 3.058e-05/1.3e-15
64 3.819e-05/5.1e-15 3.715e-03/1.1e-15 2.891e-03/6.7e-16 7.643e-06/1.6e-15
FP sphere  stops-at-wrong-pole(R0,R+)  GD-wrong(R0,R+,1-dot)  mean drift16:128(GD0,GD+,GDalign,flow)
S2 9 0 | 51 51 1 | 0.004283 0.002977 0.2214 0.1898
S3 9 0 | 56 56 1 | 0.007466 0.00532 0.2286 0.1933
Q delta/reflection/WY OK; FP d=4 L=128 C=32 all-prefix/WY max=6.135e-15
FP d=16 C=32 balanced vs serial, compact WY max=2.000e-14
Q reciprocal DM, dissipation, noncontractive XAXB OK; FP sigma/Huber/causal max=6.728e-15
FP plant fit |dtheta| iid=0.01353 projected=5.467e-16
FP MP99/edge=1.0214 trials=200; mean relative loss deltas over seeds 101,202,303
case         edgeRatio KS   r99     base     swap     perm     bulk     zero
whole        0.645 0.333  0  0.00027        2      1.8      1.9        1
iid-resid    0.906 0.062  0  0.00027 -6.6e-07 -1.6e-06    8e-07 -0.00027
miss-rank1   1.437 0.290  1  0.00027  0.00047  0.00011  2.8e-06 -0.00024
heavy        1.134 0.169  2  0.00027  1.4e-19  1.4e-19  2.2e-19  -0.0001
null-col     2.000 0.500  1        0    0.025        0        0        0
orthogonal   0.500 0.036  0        0      1.9      1.9        2        1
locked-iid   0.906 0.031  0        0      1.4      1.4      1.4        1
FP reservoir refit max rel=2.364e-14 sign flips=0/768; rank8 population loss=0.5062
PASS rejected 36 mutations/counterclaims (21 distinct)
```
