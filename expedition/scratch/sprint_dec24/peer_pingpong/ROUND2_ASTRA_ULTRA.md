# Round 2 · How much memory must escape contraction?

**Astra Ultra · 25 December 2026 · CPU only**  
[Independent oracle](verify_round2_adversarial.py) · [Exact output](ROUND2_ORACLE_OUT.json) · [Receipt](../ROUND2_ASTRA_ULTRA_RECEIPT.md)

## §1 Executive verdict on Round 1

**Advance a minimum-memory theorem. Keep PCS as a local solver. Reject the universal PCS-WY architecture.** Starting from a task's minimal finite machine $Q$, merge states that become identical after **every** continuation of length $H$. On a uniform integer grid of span $L$ with an implemented contraction $q<1$ in the sup norm, $H$ is the first zero of $d_0=L,\ d_{i+1}=\lfloor qd_i\rfloor$. The minimum number of protected states in an exact implementation with an autonomous protected update is

$$
\boxed{\quad |C|_{\min}=|Q/E_H|,\qquad
s E_H t\ \Longleftrightarrow\ \forall w\in\Sigma^H,\ T_w s=T_w t.\quad}
$$

§4 gives the lower bound and a matching integer construction with no redundant reachable states, for unrestricted finite workspace width. For a 12-symbol delay plus parity the exact minimum at $q=1/2$ is **5 protected bits on A8 and 1 on Q1.15**, alongside transient storage. `B4` checks all 65,536 transitions across the two implementations. A machine without the required protected states must fail some continuation or violate a hypothesis. This is a design test before training. It makes no assumption that unconstrained English has a finite exact machine.

| Proposal | Verdict and novelty | Surviving use | Decisive failure |
|---|---|---|---|
| PCS-WY | **REVISE** · factors, spin flow, affine product, WY are `N0`. Ordered lowering and a cap-certified substep are `N1`. | Frozen transport, bounded chunks, one explicit affine carry | A polar-distance identity does not bound pairs. Two states expand by $5/4$. Tying the write cancels the advertised steady-state resonance. `P1,R2,W3–4` |
| SG-Hub | **REVISE** · partial isometries, whitening, Schur and Shannon identities are `N0`. A posterior test at each dock is `N1`. | Preserve fault-relevant distinctions before whitening, audit incoming observations separately | Dropping the nuisance sensor can cost the entire $1002001/2001$ optimal SNR ratio. A strict eigengap can coexist with erasure of one task bit. `S1–3,I1–3` |
| Strang-D4-PCS | **KILL as specified** · stencil and splitting are `N0`. The repaired color sweep is a testable `N1` transfer. | Split the actual tangent vector field, enforce the intended group action | A heat step leaves the product of spheres. A symmetry-preserving order and a stability proof for the coupled step are missing. `D1–3,G1–2` |
| Quantized recurrent realization of a task quotient | **ADVANCE** · underlying minimization and synchronization are `N0`. The sharp protected-state budget and construction are the candidate result, `N2?` only. | Choose persistent capacity from future distinguishability and implemented forgetting | A binary fault alone can require infinitely many exact states. `B1–5,I6` |

**Zero `N2` promotions.** A focused prior-art check finds [Möbius spin dynamics](https://arxiv.org/abs/1610.00762), [generalized phase Householders](https://arxiv.org/abs/0708.2811), [compact WY](https://epubs.siam.org/doi/10.1137/0910005), [DeltaProduct](https://arxiv.org/abs/2502.10297), [Landau–Lifshitz splitting](https://epubs.siam.org/doi/10.1137/15M103529X), [minimal predictive states](https://arxiv.org/abs/cond-mat/9907176), [sufficient information transition systems](https://lavalle.pl/papers/SakWeiLav23.pdf) and, especially, the [synchronizing sequence of automata, §4](https://arxiv.org/pdf/2004.08478#page=22). The last already iterates identification of identical successor rows. Priority for the constrained realization result has not been established.

### Evidence boundary

I read the [seven image transcriptions](PEER_IMAGES_VERBATIM.md), [Round 1](ROUND1_NEON_XHIGH.md), [its oracle](verify_round1_identities.py) and [stdout](ROUND1_ORACLE_OUT.json) directly. The local `SHA256SUMS` verifies all four. The [excavation](../PEER_LPI341_EXCAVATION_RECEIPT.md) supplies the cached paper contracts. The [grounding receipt](../NRDXP_GROUNDING_NECESSITY_RECEIPT.md) and [findings](../nrdxp_grounding_necessity/FINDINGS.md) specify finite laws and closure. The [Dory report](../DORY2_LYAP_AND_SU2_LLG_REPORT.md) supplies measured results. I use the independent Lean receipts for [LLG and rounding](../OPUS56_LLG_EWALD_LEAN_RECEIPT.md), [WY and escapement](../OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md), [board Schur blocks](../OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md) and [orientation](../OPUS56_CAUCHY_BINET_FADDEEV_RECEIPT.md) within their printed hypotheses. Those builds were not rerun. Round 2's general arguments below are proofs on paper. The named oracle groups check exact witnesses, finite enumerations and algebraic consequences, without evaluating transcendental functions numerically.

Image 4 is distributivity, with a sum of outer products. It does not imply an ordered erase rule or softmax. Images 2–3 supply no limiting decoder derivation or necessity proof. Image 5 changes 3.59M parameters to 3.13M, loses speed at length 128 and reports a W8A8 change of +0.0004 bpb. Its $K=16$ PPL 17.02 exceeds its own $K=6$ value 9.40. Image 1's drift and Image 6's arena scores are leads, with no reproduced training logs here. Image 7 explicitly assigns $QQ^\top=I$ to **Visus**. It gives Soma's shape without that equation. The dimensional failure is in extending the convention to every column.

## §2 Adversarial tests and the five requested attacks

Use $a=r e^{i\phi}$, $\beta=1-a$, $H=I-\beta uu^*$, $P_j=H_j\cdots H_1$. A star denotes complex adjoint. Sequence length is $n$, recurrence depth $K$, and $T$ is triangular. The field is $B$, Gilbert damping $\alpha_G$, precession $\gamma_p$, oscillator decay $\gamma_d$, and an optional memory decay is $\alpha_t$. The grid span $L$ in §4 counts integer **intervals**.

### 2.1 Attack 1 · Ordered products, conditioning and the affine write

**The exact loss ledger** (`W1–W3,S4`). Even with nonunit keys put $\ell_i=2\Re\beta_i-|\beta_i|^2\|u_i\|^2$. Direct multiplication and telescoping give

$$
I-H_i^*H_i=\ell_i u_i u_i^*,\qquad
I-P_n^*P_n=\sum_i\ell_i P_{i-1}^*u_i u_i^*P_{i-1}.
$$

For unit keys $\ell_i=1-r_i^2$. The exact norm-preserved subspace is the intersection of the kernels $u_i^*P_{i-1}$ over positive defects. If all steps are strictly lossy on their axes, equality forces each earlier factor to fix the vector, hence the intersection is $(\mathrm{span}\{u_i\})^\perp$. Intervening unitary steps may rotate the protected direction. A key orthogonal at insertion need not be protected tomorrow. A scalar decay below one attenuates even the complementary directions.

For unit keys, $|\det P_n|=\prod_i r_i$ and $\sigma_{\min}(P_n)\ge\prod_i r_i$. Positive radii give full exact rank. Repeating $u=e_1$ in dimension two gives $\operatorname{diag}(2^{-n},1)$ at $r=1/2$, attaining $\kappa_2=2^n$. Alternating $e_1,e_2$ gives $2^{-1}I$ every two steps, condition one with vanishing scale. Two orthogonal zero-radius erasures give the zero matrix. Distinguish determinant decay, loss of numerical rank, exact rank loss and relative conditioning.

**Convention and a zero-safe triangular identity.** Let $U=[u_1,\ldots,u_n]$, $G=U^*U$, $L_-=\operatorname{tril}(G,-1)$, $D=\operatorname{diag}\beta_i$, $C=(I+L_-D)^{-1}$. Then

$$
P_n=I-UTU^*,\qquad T=DC=D-DL_-T,\qquad
\boxed{T+T^*-T^*GT=C^*\operatorname{diag}(\ell_i) C.}
$$

To prove the product formula, the vector of successive pre-update key readings satisfies $y=U^*x-L_-Dy$. For the defect multiply both sides by $C^{-*}$ and $C^{-1}$. The strict triangles cancel, leaving $D+D^*-D^*\operatorname{diag}(G)D$. This works for repeated, zero and unnormalized keys and zero gates. Only for nonzero gates does $T^{-1}=D^{-1}+L_-$ exist. A new left factor appends the bottom row $(-\beta u^*UT,\ \beta)$, and the lower block at a chunk merge is $-T_2 U_2^* U_1T_1$.

At $u=0,\beta=1$, $H=I$ while $T=[1]$ has coefficient defect $[2]$. Multiplication by $U$ hides it. Removing this idle factor or setting its gate to zero restores a zero coefficient defect there. Preserve any independent decay or bias. For $u\ne0$ unitarity forces $\ell=0$. For genuinely contractive steps the right side records loss. This resolves `wy_orthogonality_fails_at_zero`.

[Round 1 lines 230–234](verify_round1_identities.py#L230) compute $H_4\cdots H_1$ with chronological columns. The Lean convention writes $H_1\cdots H_n$ and appends on the right, with upper column $-\beta T U^*u$. To describe the **same product** in upper form reverse the keys and associated gates, $U'=UJ,\ T'=JTJ$ for reversal $J$. Taking $T^*$ also conjugates phases and generally changes the product. Even two real SPD factors on $e_1,(3,4)/5$ with $\beta=1/2$ fail to commute. In Dory's three substeps decay is applied once on entry. Exact affine composition is $(A_2A_1,A_2B_1+B_2)$, with $B=B_3+H_3 B_2+H_3H_2B_1$. The uncompressed triangular storage grows quadratically in factor count. Associativity gives a parallel scan of known maps. It does not make state-dependent parameters available in advance.

**Sharp worst case for the triangular system.** For unit keys and nonzero gates, the coefficient of an earlier injected reading gives
$$
T_{ij}=-\beta_i\beta_j u_i^*H_{i-1}\cdots H_{j+1}u_j\quad(i>j).
$$
Thus $|T_{ij}|\le4$ and
$$
\kappa_\infty(T)\le(4n-2)(n-1+1/\min_i|\beta_i|).
$$
Repeated $\beta=2$ along one axis attains $(2n-1)^2$ by summing absolute row entries, although the state map is unitary. Repeated real $\beta=1-r>0$ gives $\beta(2-r^{n-1})(1/\beta+n-1)$, linear for fixed $r<1$. For $r_i\le\rho<1$ the defect identity also gives $T+T^*\succeq [(1-\rho)/(1+\rho)]T^*T$, so $\|T\|_2\le 2(1+\rho)/(1-\rho)$ by Cauchy–Schwarz. Tiny gates can still spoil conditioning, as $T=\operatorname{diag}(1,2^{-32})$ shows. Small radii by themselves do not cause exponential triangular blowup. **Subtraction** can destroy relative accuracy in $1-(1-2^{-n})$ even with a well-behaved triangular solve.

**Affine repair and its limit** (`W4,Q3`). In one scalar coordinate $F(s)=s/2+1/2$ maps $2$ to $3/2$ and its unit projection $1$ to $1$. Preserve the denominator by evolving $(X,w)\mapsto(AX+wB,w)$ and reading $X/w$. Common nonzero rescaling then commutes with the whole affine update. Independent row normalization without scales loses information. Unit crest can be imposed on a separate block readout, with magnitudes retained if needed. Neither bounded crest of the raw memory nor bounded precision of the denominator follows. With $a=-1,\ v_t=(-1)^t$, $s_0=0$ the tied update gives $s_t=2t(-1)^t$.

For a homogeneous chunk, unit input, exact factors and additive local errors $\eta_i$ in spinor norm, the final absolute error is at most $E=\sum_i\eta_i$. The true norm is at least $m=\prod_i r_i$. For $E<m$ the Bloch chord error is at most $2E/m$ by the angle to a ray intersecting the error ball. Use actual intermediate norm lower bounds and include coefficient and rescaling error. A single aligned component $2^{-17}$ rounds to zero in Q1.15. A floating exponent range, a fixed-point grid and cancellation have different limits. Round 1's mantissa-only chunk rule cannot certify any of them. With grid unit $v=1/127$, two rounded multiplications by $3/5$ retain $v$, while a single rounded multiplication by $9/25$ yields zero. Scan seams and rollback must be specified at the implemented arithmetic level.

### 2.2 The projective boundary, exact exponents and precision floor

**Which map?** (`P1–P3`). Fix a nonzero field $B=|B|\hat n$. In the eigenbasis ordered $+,-$ the spinor generator $(\alpha_G-i\gamma_p)B\cdot\sigma/2$ is diagonal. After division by the first exponential its flow is $\operatorname{diag}(1,a)$ with $a=e^{(-\alpha_G+i\gamma_p)|B|h}$. Write $w=\psi_-/\psi_+$ and $s=(2\Re w,2\Im w,1-|w|^2)/(1+|w|^2)$. Then $w'=aw$. Differentiating gives $\dot s=-\gamma_p s\times B-\alpha_G s\times(s\times B)$, as long as the field is treated as prescribed in the linear lift. The energy derivative for a varying field includes $-\dot B\cdot s$ alongside $-\alpha_G\|s\times B\|^2$. Exponentiating a frozen field is exact within a constant segment. It is generally first order for left-endpoint freezing of a changing coupled field.

For $a\ne0$ a scalar multiple lies in $SL(2,\mathbb C)$. Projectively this is a Möbius transformation, a boundary action of a hyperbolic three-space isometry. A unitary member acts as a round-sphere rotation. For $r\ne1$ the invertible member is conformal with variable area factor, so it need not preserve the sphere's symplectic area. On the active axis it is also Cayley with $y=(1-a)/(1+a)$, $\Re y=(1-|a|^2)/|1+a|^2$, except at $a=-1$. None of these descriptions guarantees round-metric contraction.

For unit ray representatives $x,y$, put $z_x=s(x)\cdot\hat n$ and $D_r(z)=\|Hx\|^2=(1+r^2+(1-r^2)z)/2$. For any invertible $2\times2$ matrix $A$, Bloch chord $d$ satisfies
$$
d(s(x),s(y))=2|\det[x,y]|,\qquad
\frac{d(s(Ax),s(Ay))}{d(s(x),s(y))}
=\frac{|\det A|}{\|Ax\|\|Ay\|}.
$$
Here $s$ normalizes representatives. The first equality follows by expanding the determinant squared as $1-|x^*y|^2$, and the second follows by multiplicativity. This gives three different answers for $0<r<1$.

* **Basin and distance to the attractor.** For $z>-1$ all finite $w$ converge to zero. The squared distance ratio to north is $r^2/D_r(z)$, with its continuous limiting value at north. At south it is 1. On $z\ge c>-1$ there is a uniform pole bound $r/\sqrt{D_r(c)}$. On the whole punctured sphere the supremum is 1. In the unbounded Euclidean $w$ chart the Lipschitz constant is $r$, a different metric near south.
* **Pairwise contraction.** For distinct rays the squared ratio is $r^2/[D_r(z_x)D_r(z_y)]$. Thus a domain with at least two points has Lipschitz constant below 1 exactly when the infimum of those products exceeds $r^2$. On the invariant closed cap $z\ge c$, $-1<c<1$, the sharp constant is $q_c=r/D_r(c)$, attained by two points on its rim. It is below one iff $c>-(1-r)/(1+r)$. Equality gives a nonexpanding cap. The open threshold cap shrinks every distinct pair but lacks a uniform gap. Over the full sphere the supremum is $1/r$. The condition uses the Bloch chord. On a cap with $c\ge0$ a shortest great-circle arc stays inside (choose an equatorial arc at antipodal rim points), so the derivative gives the same sharp intrinsic constant by integration and local limits. With $r=1/2$, take $w=\pm2$ for squared gain $25/16$, $\pm(1+i)$ for gain 1 and $\pm1$ for $16/25$. The Lean cap qualification for explicit LLG is a pole bound. The pair theorem here uses the exact projective step.
* **Tangent spectrum.** Both real tangent singular values are $r/D_r(z)$. For the $k$-fold fixed map both finite-time exponents equal $k^{-1}\log(r^k/D_{r^k}(z))$. Their limits are $\log r$ twice away from south and $-\log r$ twice at south, per step. The antipode has positive tangent growth despite constant pole distance. At $r=1$ both are zero. At $r=0$ the map is constant off its kernel, derivative zero there, undefined at south. For arbitrary exogenous invertible products the two exponents at finite $k$ are $k^{-1}\log(|\det P_k|/\|P_kx\|^2)$ for unit $x$. A limit requires a hypothesis. Alternating the two diagonal losses yields zero asymptotic exponent. A subsequent oblique key $(3,4)/5$ distinguishes $(1,r)$ and $(1,ir)$ by norm. Fixed-axis phase independence does not extend to coupled trajectories.

**Kill strict solver dominance** (`P4`). Put $x=h\alpha_G|B|,\ g=\gamma_p/\alpha_G$. Writing $t=xg/2$, the explicit and midpoint squared factors are
$$
\frac{(1-x)^2+t^2}{1+t^2},\qquad
\frac{(1-x/2)^2+t^2}{(1+x/2)^2+t^2}.
$$
The Padé proxy sets $t=0$ in the second expression. At $x=1,\ g=1/10$, the squared polar factors obey
$$
q_{\mathrm{explicit}}^2=1/401
<q_{\text{Padé}}^2=1/9
<q_{\mathrm{midpoint}}^2=101/901
<1/8<e^{-2}.
$$
Indeed $e^2\le37/5<8$ by summing through term four and bounding the tail starting at term five by a geometric series of ratio $1/3$. Adding $(xg/2)^2>0$ to the numerator and denominator of the Padé square increases the ratio toward 1. This proves just the Padé-versus-midpoint statement. At $x=2$ Padé kills an eigenline and the explicit polar factor is one. At $x>2$ the latter exceeds one, which is local instability, with the sphere still bounded. [Round 1 lines 419–423](verify_round1_identities.py#L419) never tested the advertised strict comparison with explicit Cayley. Exact flow and fastest numerical damping are different objectives.

**Explicit quantization contract** (`Q1–Q3,P1`). Given an exact unit output plus a perturbation of norm $\eta<1$, exact normalization has the sharp norm-ball envelope
$$
b(\eta)=\sqrt{2-2\sqrt{1-\eta^2}}.
$$
The worst ray is tangent to the ball, giving sine $\eta$. At $\eta=3/5$ take $(16,12)/25$ near $(1,0)$. The weaker $2\eta$ also suffices. Signed Q1.15 here means nearest then clip to $[-1,1-2^{-15}]$, so each coordinate error is at most $2^{-15}$, attained at $+1$. Thus $\eta_{15}^2\le3/32768^2$. Symmetric A8 uses integers $-127,\ldots,127$ divided by 127. For Bloch triples the Lean [parity argument](../opus56_householder_wy_escapement_lean/HouseholderEscapement/GridRounding.lean#L107) gives
$$
\eta_8^2\le\frac{3-1/509}{64516}=\frac{763}{16419322}
<\frac{465}{10^7}
=\frac{3}{64516}-\frac{3}{32258000000}.
$$
For $Y_j=2Ls_j$, $n_j$ its nearest even integer divided by two, put $t_j=1-|Y_j-2n_j|$. An adjacent odd integer is distance $t_j$ away. Three odd squares differ from $4L^2$ by at least one, so $(4L+1)\sum t_j\ge1$. Sum $(1-t_j)^2\le1-t_j$. This controls squared **pre-normalization** error. Simple dimension counting alone misses the printed cutoff.

For a checkable W8A8 instance, hold the axis exact, store the two real components of $a$ on the symmetric W8 grid, compute the chart update and Bloch conversion exactly, round the three outputs to A8 and normalize exactly for reuse. For Q1.15 use that grid for both. This specifies stored operands and ideal wide arithmetic. For $|w|\le R$ and multiplier error $\Delta a$ the extra chord is exactly
$$
\frac{2|w||\Delta a|}{\sqrt{(1+|aw|^2)(1+|(a+\Delta a)w|^2)}}\le2R|\Delta a|.
$$
Set $\epsilon=2R|\Delta a|+b(\eta)+\epsilon_{\mathrm{other}}$, where the final term bounds axis, accumulator, clipping beyond the chosen grids and imperfect normalization in chord units. For a cap of radius $R=\sqrt{(1-c)/(1+c)}$ in the chart, require $q_c<1$ and $\epsilon\le (1-r^2 R^2)/(1+r^2 R^2)-c$. The latter keeps the approximate orbit inside by bounding the change in $z$. Induction now gives
$$
e_K\le q_c^K e_0+\epsilon\frac{1-q_c^K}{1-q_c}.
$$

At $r=1/2,c=0$, $q_c=4/5$, the margin is $3/5$. With $\epsilon_{\mathrm{other}}=0$, the Q1.15 weight term is at most $\sqrt2/32768$ since weights avoid saturation, and $b<2/32768$. The depth-uniform error from equal starts is **below $20/32768$**. W8A8 gives weight term $\le\sqrt2/127<12/1000$ and $b<7/1000$, hence **below $19/200$**. The oracle checks $b<t$ through $\eta^2<t^2-t^4/4$ for these small $t$. Replacing W8 by symmetric W4 gives only $\sqrt2/7+7/1000<210/1000$ per step in this certificate. That bound provides little decision protection. These are sufficient upper bounds under explicit arithmetic, not tight maxima over all quantizer cells. An unqualified W8A8 model lacks scales, rounding schedule and error budget.

Without normalization the radial multiplier of a radius-preserving extension is one. Projectivization discards radial scale when defined. The independent switching-field control measured about **17.3% loss of squared norm** under truncation at 4096, not a universal nearest-rounding loss. Even with normalization the two rays $w=\pm1/(8L)$ round to the same triple on each stated grid. Unit blocks ensure $\mathrm{peak}/\mathrm{RMS}\le\sqrt3$ over the concatenated triples, with equality at a coordinate pole. They do not protect a sign label, the unprojected state, the logits or a global statistic using another denominator.

### 2.3 Attack 2 · What one complex step buys

**Exact count at equal real dimension** (`R1`). Realification $\mathcal R(A)=\left[\begin{smallmatrix}\Re A&-\Im A\\\Im A&\Re A\end{smallmatrix}\right]$ preserves products and commutes with $J=\mathcal R(iI)$. A complex axis defines the real two-plane spanned by $\tilde u,J\tilde u$. On it the operator is $rR_\phi$ and elsewhere identity. For real symmetric factors $F=I-\beta vv^\top$ with unit axes and $0<\beta\le2$, the minimum for $0<r<1,\sin\phi\ne0$ is **exactly three**.

* Two factors $GF$ would have to span this plane by $\operatorname{rank}(I-GF)=2$. On it $G^2=r^2F^{-2}$. In the eigenbasis of $F=\operatorname{diag}(s,1)$, $G^2$ must have entries $r^2/s^2,r^2$. It needs one eigenvalue 1, hence $|s|=r$. Its distinct eigenspaces force $G$ diagonal in the same basis. A nonscalar rotation is impossible.
* Take $F=\operatorname{diag}(-r,1)$, $G=\operatorname{diag}(1,r)$, $C=R_\phi\operatorname{diag}(-1,1)$. The last is a reflection and $CGF=rR_\phi$. At $(\cos\phi,\sin\phi)=(-7,24)/25$ its normal is $(3,4)/5$. About a common center $x_\star$ use each $x\mapsto Fx+(I-F)x_\star$ and likewise for the other factors. The translations telescope. Per column $x_\star=u v^*$ gives exactly the PCS tied write, with any common decay applied at entry.
* Two suffice for a nonidentity undamped rotation by the two-reflection construction, for damped $\pm I$ by orthogonal axes, and for the zero plane map. Rank two forces two in those cases. Identity uses zero. The result allows the endpoint $\beta=2$ and does not prove the same upper bound for open gates.

The complex step saves sequential axial factors and enforces the $J$ symmetry. Its homogeneous generic family has $2d-2$ real axis parameters after phase quotient and two scalar parameters. Untied real axes may spend more but the construction can tie them. A real two-channel scaled rotation is precisely equivalent. A real $SO(3)$ block already implements the unitary Bloch action and a real nonlinear sphere map implements the damped action. No strict Pareto result follows for information, flops, parameter count or accuracy. The affine center transforms too if global covariance is desired. An integer square grid even breaks arbitrary rotations, as rounding $(3,4)/5$ in unit grid coordinates gives $(1,1)$.

### 2.4 Escapement and demodulation

**A hidden cancellation** (`R2,R3`). In Round 1 §3.1(A), with $\alpha_t=1$, fixed unit key and fixed target $v$, its coordinate obeys $x'=ax+(1-a)v$. For $|a|<1$, the steady state is **$v$ for every phase**. The resonance/antiphase ratio for a fixed nonzero target is **1**. [Theorem 5's code](verify_round1_identities.py#L478) holds the additive kick fixed instead. To realize that experiment, untie $b$ in $x'=ax+b$ or compensate $v=b/(1-a)$ and charge its dynamic range. For fixed $b\ne0$, fixed spacing $h$ and $|a|=q=e^{-\gamma_d h}<1$ the on/off amplitude ratio is $(1+q)/(1-q)=\coth(\gamma_d h/2)$. Varying the spacing from $h$ to $2h$ at $\omega h=\pi$ gives $1/(1-q)$, while DC gives $1/(1+q)$. Their quotient is the same coth. A positive leak still responds to changed time gaps.

For a real scalar multiplier $0<|\lambda|<1$, $\lambda^P\le|\lambda|^P<\lambda^2$ for $P\ge3$. Thus period two beats each such period for equal impulses. Negative multipliers can favor two, positive ones favor one. The necessity statement concerns this single linear time-invariant scalar, with nonzero kicks. A clocked register or two real coordinates evade it.

For $\lambda=r_0e^{2\pi i/P^*}$ use $D_P=1-2r_0^P\cos(2\pi P/P^*)+r_0^{2P}$. Unique global maximization of amplitude at $P^*$ is **equivalent** to $D_P>D_{P^*}$ for $1\le P<P^*$, since all longer periods have denominator at least $1-r_0^P>1-r_0^{P^*}$ in modulus. At $P^*=6,r_0=1/2$, $D_1=3/4<3969/4096=D_6$. The Lean sine condition $1-r_0^{P^*}<\sin(2\pi/P^*)$ is sufficient, alongside the small-period result for 2–4. Failure of that sufficient test alone is inconclusive.

**What the carrier does.** Korobochka (138) uses $\psi=\Psi e^{-i\omega_0t}$. Conjugating $D_t$ replaces it by $D_t-i\omega_0$ and cancels the mass term in $D_t^2+\omega_0^2$. Dropping $D_t^2\Psi$ is a separate slow-envelope assumption. A central phase commutes with complex-linear kicks and disappears under Hopf projection. Only a relative phase, transformed input, measurement reference or noncentral generator can expose it. For $\dot z=(-\gamma_d+i\omega)z$ between kicks, $e^{-i\omega t}z$ receives $b_j e^{-i\omega t_j}$. A matrix frame uses $e^{-Gt_j}U_j e^{Gt_j}$. For instance $\operatorname{diag}(i,-i)$ conjugates the coordinate swap to its negative. There is no required electron or soliton interpretation.

With known forcing subtracted, two real samples $\Delta$ apart have determinant $-e^{-\gamma_d\Delta}\sin(\omega\Delta)$, zero on an alias grid, $-18/25$ for attenuation $9/10$ and sine $4/5$. At carrier $i$ per tick with unit kicks, zero initial state and common release at tick 4, slots $\{0,4\}$ yield 2, $\{2,4\}$ yield 0, and $\{0,2\},\{1,3\}$ both yield 0 despite distinct order-in-time labels. Full $SU(2)$ earns a test when kicks need noncommuting order. The oracle uses determinant-one diagonal and mixing rotations that produce distinct final rays under exchange. A timestamp register is the required null. Spatial zeros in `relu²` supply no periodicity evidence.

### 2.5 Attack 3 · Matched graph dynamics, splitting and orientation

**A local strip with every modal gain matched** (`G1,G2`). For $n=6,8,12$ take the unweighted path Laplacian $L_p$ (endpoint degree one). In a two-real-coordinate tangent field put $c=\alpha+i\gamma=(3+4i)/20,\ t=|c|^2=1/16,\ J=I-cL_p,\ q=4/5$. Compare one macrostep each of

$$
A=qJ^2,\qquad B=qJ^*J,\qquad Z=q(I-\alpha L_p)^2.
$$

$Z$ is the literal zero-precession null. $B$ reverses precession in the second substep and gives a **real nonnegative** zero-phase diffusion. Its nearest-neighbor weight before $q$ is $2\alpha-t(\deg i+\deg j)>0$, distance-two weight $t$, diagonal a sum of squares. All are normal, two-hop and have $\|\cdot^K\|_2=q^K$ by the constant mode and $\lambda(L_p)\in[0,4]$ from the edge quadratic form. Indeed $|1-c\lambda|^2=1-2\alpha\lambda+t\lambda^2\le1$. Moreover $(A^K)^*A^K=(B^K)^*B^K$ for **every** $K$. There is no non-normal transient or slower modal attenuation to explain a difference between $A$ and $B$.

Start at the left endpoint and read the right. Let $d=n-1$ and $K=n/2$, the first possible macrostep. Divide out $q^K$. Of $n$ substeps, exactly one stays and $d$ move right. In $A$ the stay contributes $1-c\deg i$ at vertex $i$. In $B$ each stay removes one of $K$ copies of $c$ or $\bar c$ from the all-move product $t^K$. Summing and using $\sum\deg i=2d$ gives

$$
G_A=c^d(n-2dc),\quad G_B=t^K(n\alpha/t-2d),\quad
G_Z=\alpha^d(n-2d\alpha),\quad
|G_A|^2-G_B^2=n^2\gamma^2t^{n-2}.
$$

| $n$ | $20^n\Re G_A$ | $20^n G_B$ | Fixed positive real readout |
|---:|---:|---:|---|
| 6 | −145970 | 68750 | sign reverses |
| 8 | 9923218 | 2031250 | larger positive margin |
| 12 | −9075029926 | 1660156250 | sign reverses |

For a phase-aligned two-quadrature detector the magnitude gain is strict at $\gamma\ne0$. For a fixed detector at angle $\theta$, the exact improvement criterion is $\Re(e^{-i\theta}(G_A-G_B))>0$. A sign bit is correct when its signed response is positive. Under $\gamma_p=0$ a single prescribed field leaves a meridian invariant, but changing axes already removes that restriction. The strip is a linearized transport test, not a training explanation. Image 6's 77.5 vs 63.3% (+14.2 pp) coexists with 45.0 vs 45.9% static zero-shot accuracy and different finite kick rates. Neither a ballistic law nor a causal attribution follows. The B arm isolates phase more sharply than matching one empirical Lyapunov slope.

**Repair the splitting** (`D1,D2`). For the interior nine-point stencil $(4\,\mathrm{axial}+\mathrm{diagonal}-20\,\mathrm{center})/6$, the Fourier coefficients at $k_x^2,k_x^4,k_x^2k_y^2$ are $-1,1/12,1/6$. On a zero-padded board a constant gives $-11/6$ at a corner. Graph degree correction is required for no flux. $D_4$ commutation still holds for the padded stencil. A stencil is not its heat exponential. Even exact two-site heat mixing can average orthogonal unit spins toward the interior. A half-half average has squared norm $1/2$. A subsequent map on rays needs a specified nonzero lift. Independently freezing all interacting fields is not a Strang decomposition of their ODE.

Instead split the actual exchange field by four site colors $(i\bmod2,j\bmod2)$ on a nonperiodic board. No distinct nine-point neighbors share a color. The self term drops out of both cross products. For one color hold all other spins fixed and integrate only that color exactly by PCS with its **neighbor-only** field, using identity at zero field. This assumes no other same-color or nonlinear self dependence. Sweep $0,1,2,3,3,2,1,0$ for half times. Each subflow stays on its sphere. The formal product has degree-one coefficient 1 for each generator and degree-two coefficient $1/2$ for each ordered pair by palindromic symmetry, checked in the free algebra. Hence local error $O(h^3)$ for smooth flows, with no blanket contraction guarantee.

A fixed sweep order can break $D_4$. The swap of two triangular shear generators already changes their symmetric composition. For a reference equivariant solver, average $g^{-1}S_h(g s)$ over the eight group elements, then normalize each output when nonzero. Reindexing proves equivariance. For small $h$ each summand differs from the same equivariant exact flow by $O(h^3)$, so the smooth radial projection preserves order. Flag zero means as failures. The extra sweeps, projections and recomputation count toward cost. This construction is neither a global linear scan nor a guarantee of geometric integrator properties beyond those proved.

**What the representation can erase.** The board fixed-cell vector is $(64,0,0,0,0,8,0,8)$. Character inner products give multiplicities $(10,6,6,10,16)$ and ranks $(10,6,6,10,32)$. Their squared **multiplicities** sum to 528, the dimension of the general equivariant linear operator algebra. A board state still has 64 coordinates. The signed orbit of $(0,1)$, rotations positive and reflected rotations negative, has squared norm eight and zero orbit means. Its rank-one outer product is a nonzero equivariant map invisible to the 10-orbit compression. A stencil commuting with the group preserves sectors as subspaces, without an injectivity guarantee on them. The cubic ratios $2048/83$ and $2048/51$ concern block solves under symmetry, excluding basis changes. They are not measured speedups. An asymmetric sensor update may break the block decomposition.

**Chirality** (`D3`). If both factors transform on the right by $R^\top$, then $M=U^\top F$ becomes $RMR^\top$ and its determinant is blind. If $U$ is invariant and $F$ equivariant, $\det M'=\det M\det R$. For rows $(1,2),(0,1),(1,1)$ and invariant weights selecting the first two rows, a mirror changes the determinant from 1 to −1 with identical Gram data. Nonzero one-sided determinant certifies separation for that action. Zero is inconclusive. This condition concerns that moment construction, not every possible chiral observable.

For a site permutation only, internal cross products commute with the permutation. If internal polar vectors also reflect, $(Rs)\times(RB)=\det(R)R(s\times B)$. Give precession a pseudoscalar coefficient, use consistent axial representations, or restrict the internal group. A board scalar invariant readout cannot distinguish a position from its mirror. Keep a sign representation such as $A_2$ when labels demand it. When the label depends on handedness, a square $O(k)$ ambiguity needs oriented paired anchors or a parity channel. Imposing ambient $SO(k)$ alone fails for a tall frame. $\operatorname{diag}(-1,1,-1)\in SO(3)$ reflects the first two coordinates on their plane. Record orientation on the image. An orientation-insensitive task may legitimately quotient it out.

### 2.6 Attack 4 · Capacity of a reciprocal delta bank

**Correct the experiment before extrapolating it.** The [Task B generator](../dory2_lyap_su2_probe/su2_llg_ewald_ablation.py#L545) and [actual calls](../dory2_lyap_su2_probe/su2_llg_ewald_ablation.py#L1063) use **eight distinct bindings from 16 keys, 16 possible values and six queries**. The decoy independently redraws prefix values while retaining original answers. The [scan](../dory2_lyap_su2_probe/su2_llg_ewald_ablation.py#L739) has 16 Fourier angles, hence $d_k=32,d_v=24$, reads before writing, and uses learned sigmoid gates and distinct queries. Round 1 §5's one needle and $d_k=24$ are incorrect. The reported three-seed 100% at 128 and 512 tokens, 4.17% decoy and 6.03% local-only recall are valuable, but the active alphabet fits inside the key dimension. Even eight arbitrary four-bit values at specified addresses require only 32 bits. Local-only drift was +0.0011 at near-chance recall. The Ewald arm had larger drift, +0.0078, at perfect recall. On the separate Task A, zero measured Q1.15 accuracy drop coexisted with 31.13% raw OOD accuracy vs 44.32% for the fixed-point-regularized looped baseline.

**Exact fixed-key answer** (`M1,W2`). Use one value column, $s_0=0$, unit $u_i$, $H_i=I-\beta_i u_i u_i^*$ and no global decay. Define
$$
b_i=H_N\cdots H_{i+1}\beta_i u_i,\quad
C_{ji}=q_j^*b_i,\quad
\hat v_j=\sum_i C_{ji}v_i.
$$
For fixed queries and keys independent of centered, independent, unit-variance values,
$$
\mathrm{SNR}_j=\frac{|C_{jj}|^2}{\sum_{i\ne j}|C_{ji}|^2},\qquad
\mathrm{MSE}_j=|1-C_{jj}|^2+\sum_{i\ne j}|C_{ji}|^2.
$$
A nonzero signal with zero noise has infinite SNR. A zero output is a recall failure. Define capacity for a **specified sequence family** as the largest load with worst requested MSE at most $\epsilon$, or state a distributional alternative. At full overwrite $\beta=1$, $\sum b_i b_i^*=I-P_NP_N^*$ by reverse telescoping, giving exact row energy $1-\|P_N^*q_j\|^2$ for unit queries. For $u_1=e_1,u_2=(3,4)/5,q_1=e_1$, row one is $(16/25,3/5)$ and SNR $256/225$. A repeated key completely overwrites. Orthogonal keys retrieve exactly. There is no law-free single noisy $N_{\max}(d,\epsilon)$.

**Three capacity contracts.**

1. **Adversarial, independent, linear.** For any bank whose write coefficients and queries do not depend on the values, $\operatorname{rank} C\le d_k$, so $C=I_N$ requires $N\le d_k$ per independently queried scalar column. This is attainable with orthogonal full writes. For same-key queries and unit full overwrites, the first inserted vector must have norm one after all intervening projections to read coefficient one. Each later key must be orthogonal to it. Induct on the insertion index. General dual encoders allow independent nonorthogonal keys (the oracle inverts the $2\times2$ example). Under unrestricted adversarial collisions even **two** can fail. The squared Frobenius error obeys $\|I_N-C\|_F^2\ge (N-d_k)_+$ by restricting to the nullspace. Hence any average MSE target below one requires $N\le d_k/(1-\epsilon)$. Equality is possible for unrestricted rank-$d_k$ orthogonal projection. It need not be possible for a delta scan.
2. **Random writes** (`M2,M3`). Take iid unit keys with $\mathbb E uu^*=I/d$, independent writes, real $0<\beta\le1$, stationary uncentered second moment $\mathbb E ss^*=cI$ independent of future keys, $c=\beta/(2-\beta)$. For each fixed new key, $cH^2+\beta^2uu^*=cI$. Independence gives expected later transport $(1-\beta/d)^\tau I$ at age $\tau$. Querying the written key gives $\mathbb E|\hat v|^2=c$, coherent coefficient $g=\mathbb E\hat v\bar v=\beta(1-\beta/d)^\tau$, MSE $1+c-2g$ and coherent SNR $g^2/(c-g^2)$ by linear projection onto $v$. This definition includes fluctuations of the own coefficient in the noise. At $\beta=1$ the oldest-item boundary is
   $$
   N_{\max}=1+\max\{\tau\ge0:2[1-(1-1/d)^\tau]\le\epsilon\},\quad d>1,\quad 0\le\epsilon<2.
   $$
   With independent uniform one-hot buckets this is exact even from empty, since survival $p=(1-1/d)^\tau$ gives the original value and collision gives a fresh independent value. At $d=64,\epsilon=1/10$ the maximum is **4**. Survival after 63 later writes is below $3/8$, after 8191 below $2^{-180}$. These are hash-model predictions. The learned Fourier keys and data-dependent gates lack the independence assumption.
3. **Controlled routing and hybrids** (`M3,M4`). With hard one-hot replication over $J$ independent hashes, exact tags and a selector that recognizes survival, total miss probability is $(1-p)^J$. Specify collision tolerance $\epsilon$ by requiring this quantity $\le\epsilon$. Budget all tags. With disjoint heads and assignment, each head must meet its own occupancy bound, with total available rank at most the sum. Sparsity alone permits identical supports. For learned sparse keys log the realized $C$ and held-out Gram/occupancy distributions. If keys or gates depend on values, use actual prediction errors, since the independence-based variance formulas then need not hold. A window of $W$ latest bindings with writes deferred to eviction changes exposure to $\max(0,\tau-W)$. Appending $M$ scalar exponential modes plus $W$ explicit values gives rank at most $W+M+\sum_h d_h$ per scalar linear read, by factoring through the concatenated state. A mode with two weights $(1/2,1)$ misses $(2,-1)$ entirely. The finite-lag fit in the LLG receipt targets convolution. Its $\sim314$ rounding gain belongs to exponent $1/2$, versus $\sim10$ at exponent 1. It certifies no selective-retrieval guarantee.

**8K decision.** For arbitrary values over $V$ choices at $N$ fixed queryable addresses the machine needs $\ge\lceil N\log_2 V\rceil$ bits even with nonlinear reads. Two different assignments have a distinguishing query. At 8192 addresses and $V=16$ this is 32,768 bits, exceeding a single real $64\times32$ A8 bank's 16,384 bits. Count both real parts of complex storage and all layers before applying a system bound. This example cannot rule out a full multibank language model. **Do not replace NoPE 19/26/33 on present evidence.** Retain a tagged sparse/KV fallback when the task demands exact arbitrary recall beyond the certified budget, or increase protected capacity or constrain the task. Constant state is possible for bounded live sets. Arbitrary growing sets defeat any fixed finite state. No current result determines the live set of natural 8K text.

### 2.7 Attack 5 · From SG-Hub to an auditable finite posterior test

**Exactly where a bit goes** (`I1–I4,S2`). For a fixed finite target $X$, full prefix $Y$, input $E$, retained $Z$, assume $X\to(Y,E)\to Z$. Chain rule gives
$$
I(X;E\mid Y)-[I(X;Z)-I(X;Y)]=I(X;Y,E\mid Z).
$$
Use base two for bits. Equality with the input budget requires the posterior of $X$ to be constant on each supported output fiber, including the necessary conditional-independence qualification for randomized encoders. The gap telescopes along a closed pipeline by summing adjacent information drops. Pooling, normalization, invariance training, a wide-to-narrow map, summing modalities, quantizing and squaring a signed score each deserve a **separate** audit. For independent fair signs $a,b$, $a+b$ retains half a bit about $a$, and $a^2$ retains none. Merging equiprobable posteriors $3/4,1/2$ loses MI yet leaves majority error $3/8$. Positive gap alone does not imply worse top-1 accuracy.

For Soma $Q\in\mathrm{St}(d_{\mathrm{hub}},256)$, $Q^\top Q=I_{256}$, $QQ^\top=P_{\mathrm{image}}$. The centered map is injective given fixed centers. Its output covariance has rank at most 256. For Visus $QQ^\top=I$ permits a kernel of dimension $1536-d_{\mathrm{hub}}$, with $Q^\top Q=P_{\mathrm{row}}$. The decoder $Q^\top$ is injective on the hub but cannot reconstruct omitted input components. On known support a nonzero kernel is harmless exactly when no relevant posterior distinction is merged.

If $E$ is raw telemetry, $Z$ its deterministic dock code after a 256-component $b$-bit tap and $b'$-bit output coordinates, fixed clocks, scales and parameters included in $Y$, then
$$
I(X;Z\mid Y)\le\min\{H(X\mid Y),I(X;E\mid Y),256b,d_{\mathrm{hub}}b'\}.
$$
A8 gives at most 2048 incoming bits through this tap. Real rank alone imposes no such finite-bit bound. Charge data-dependent timing, actions, missingness and metadata too. For adaptive rounds with $I(X;A_t\mid Y,T_{t-1})=0$ and output closure the transcript gain is the sum of $I(X;O_t\mid Y,T_{t-1},A_t)$ before final compression. For independent fair $X,S$, $A_1=S,\ O_1=X\oplus S,\ A_2=S$ the second action contributes zero given the complete prefix and one bit when $A_1$ is omitted. This is an accounting error. Complete logs alone cannot identify a causal effect. If an action sets the later target, specify a controlled process and distinguish the exogenous fault from its outcome.

**PRH failure with no off-block mixing.** Take uniform signs $(a,b)$ and transition
$$
K_{ab,a'b'}=(1+\alpha aa')(1+\beta bb')/4.
$$
Averaging over $b$ defines $P$. The eigenfunctions $1,a,b,ab$ have eigenvalues $1,\alpha,\beta,\alpha\beta$. Hence $(I-P)KP=0$. At $\alpha=1/2,\beta=3/4$ the top centered direction is nuisance $b$, strict gap $1/4$, and all information on task $a$ is lost. Against $a$ either sign of $b$ gives squared error 2. At $\beta=0$ the good view selects $a$ perfectly and loses a fault encoded in $b$. Off-block mixing, nuisance intrusion $\beta_1>\alpha_k$ and wrong task definition are distinct failures. The $2r$ alignment lower bound uses the paper's conditional independence, hard whitening and retained nuisance dimensions. It is not a bit count. An $O(k)$ optimum orbit also needs the common pair law, admissibility and uniqueness. A soft regularizer does not inherit those premises.

**The 72 KiB qualification.** [Stage 1A](../DORY2_STAGE1A_REPORT.md#L42) reported some KL improvements. [Streaming evaluation](../DORY2_E2E_CRYSTALSPEC_REPORT.md#L84) found `damp_diag_025` worse at all four lengths. At 8K the ratios were 1.00712 vs raw 1.00560. About 48% relative L2 corresponds to about 23% squared residual. A fitted linear residual does **not** establish irreducible conditional variance, lost Shannon bits or failure of all deterministic reconstructions. For $X=ab$ the best affine prediction from fair signs has MSE 1 despite zero conditional variance given $(a,b)$. The failed adapter is a warning about the chosen decoder class.

**A dock can destroy the advantage of a linear Schur score** (`S1`). Let $C\succ0$ be total conditional noise covariance, $\mu$ target loading, and $Q$ full row rank. For $S(v)=(v^\top\mu)^2/(v^\top C v)$ put $b=C^{-1}\mu$ and $b_Q=Q^\top(QCQ^\top)^{-1}Q\mu$. Completing the square or taking the $C$-orthogonal projection gives
$$
S^\star-S_Q^\star=(b-b_Q)^\top C(b-b_Q).
$$
Indeed $QC(b-b_Q)=0$, $S^\star=\mu^\top b$ by Cauchy–Schwarz, and similarly for the restricted maximizer. Equality requires $b\in\operatorname{range}(Q^\top)$. For tall maps work on their image. With $C_{11}=C_{22}=1001/10,\ C_{12}=100,\ \mu=e_1$, optimal raw SNR $10010/2001$ falls to $10/1001$ after $Q=[1,0]$. A co-isometry discarded the very coordinate needed to cancel noise. The ratio $1002001/2001$ compares **linear SNRs**. Even in a scalar Gaussian signal model information scales as $\frac12\log(1+S)$, and arbitrary nonlinear observations have no such reduction.

**Beyond second moments.** The fair parity $ab$ is orthogonal to $1,a,b$. One selected feature $ab$ restores access. For $m=O(d)$ chosen features, compute $v=C^{-1}u$ and update $(C+wuu^\top)^{-1}=C^{-1}-wvv^\top/(1+w u^\top v)$ for $C\succ0,w>0$ in $O(m^2)$ arithmetic. Multiplying out proves the identity. The determinant ratio is $1+w u^\top v$ by a rank-one determinant expansion. For coefficient $e_p$ of $\det(I+\lambda C)$ the shift is $w u^\top B_{p-1}u$ with $B_{p-1}$ the corresponding adjugate coefficient. No extra power of $\lambda$ belongs to $e_p$. `S1` checks the two-dimensional case. These moments alone do not supply missing orientation or label interactions.

All $2^d-1$ nonconstant Walsh parities are mutually orthogonal on the uniform cube, by cancelling on a differing coordinate. A fixed feature dictionary with **exact real-linear** access to all of them needs at least that many centered coordinates. A task-specific product takes linear work. A generic guard answering whether one new labeled atom contradicts **any** old Boolean table must distinguish $2^{2^d}$ tables, since two tables disagree somewhere. It needs at least $2^d$ bits. These are restricted lower bounds, not a universal hardness result for nonlinear algorithms. With a single record and an initially absent conflicting context of new mass $1/100$, Bayes error rises from zero to $1/100$. New support can be flagged, its unseen labels cannot be certified from prior support. `I2,I4–5`

### 2.8 Dory · A terminal map is not a recurrent step

The [actual diagnostic](../DORY2_LYAP_AND_SU2_LLG_REPORT.md#L37) compares different progress schedules. Along the four-loop prefix, loop 3 to 4 changes mean L2 from 397.73 to 118.55, cosine 0.3630, reported angle $68.7^\circ$, with about $4.34\times$ tangent kick amplification at the smaller kick. Different averages need not obey single-vector identities. The drop in norm alone excludes a pure isometry on those raw vectors. Large turning angle alone cannot prove expansion. Even $R/2$ with a large rotation $R$ contracts. The clamped 4–8 measured slope −0.0533 coexists with WT2 PPL 10.68 to 50.73. Eight samples of depth do not locate an asymptotic fixed point.

Use a typed map with a protected code $c$, a workspace $w$, and a terminal observation
$$
w_{k+1}=F_c(w_k),\qquad y_K=D_c\!\left(U_c\,N_c(w_K)\right),\qquad U_c^*U_c=I.
$$
$N_c$ can retain scale separately or select a well-conditioned projective chart. Put any gain or nonlinear sensitivity in the measured terminal map. Do not feed the exit back by default. In a closed refinement $c$ contains the relevant input class and stays fixed. On a complete invariant region with $\mathrm{Lip}(F_c)\le q<1$, the geometric series gives $\|w_K-w_\star\|\le\|F_c(w_K)-w_K\|/(1-q)$. For terminal logits with Lipschitz constant $M$ to the sup norm and per-step implementation error $\epsilon$, a sufficient top-1 margin relative to ideal fixed logits is
$$
2M\left[q^K\|w_0-w_\star\|+\epsilon(1-q^K)/(1-q)\right]+2\epsilon_{\mathrm{exit}}
$$
**strictly below** the ideal top-two gap, since the two logits can move oppositely. A chart singularity invalidates a finite $M$. For progress-dependent steps use stepwise inequalities, not a fixed-point claim. Output invariance can also hold on a periodic latent orbit. A readout fixed point is not necessary for correct extrapolation.

`X1` uses $F(w)=(w+e_1)/2$ and $U=\left[\begin{smallmatrix}5&-12\\12&5\end{smallmatrix}\right]/13$. Repeated terminal application rotates a correct output away despite converged workspace. Penalizing the workspace-to-exit chord fights the design. Test a same-chart residual and output agreement separately. Dory's measured transition has no demonstrated exact factorization by this toy. A frozen state-dependent gate can also mislead. Taking gate $x$ on $[0,1]$ yields $x^2$, which fails the affine midpoint test. There is no single frozen WY scan of that endogenous recurrence.

## §3 Recursive why-peel applied to the synthesis

### Stage A · Remove the domain names

Start with a set of possible inputs, an observation, a family of continuations and a specified question. A representation $f$ partitions the inputs. The question survives exactly if its answer is constant on each relevant fiber. A next-step map descends exactly if equivalent inputs have equivalent successors. In a linear space this is a kernel inclusion. In a finite statistical experiment the answers may be posterior vectors. In a projective space the discarded variable is a common nonzero scalar. A finite-precision representation has actual lattice cells. These choices are different, and so are the legal operations after compression.

### Stage B · Four attempts to falsify that reduction

**T1 · Is the commonality just a prototype mistake?** Reverse WY's factors, discard the affine denominator or treat a tied overwrite as a drive. Each produces an exact failure before any learning occurs. Repair order, bias and drive first. A correct product can still approach a singular map, and an exact norm can still hide a missing label. The defect survives implementation repair. `W1–4,R2,I3`

**T2 · Can a change of coordinates remove it?** Complex realification, aligned axes and a monitored orthogonal frame leave the actual transition or SNR unchanged. A common phase vanishes on a ray. A square lattice breaks arbitrary rotational covariance. Exposing a hidden signed coordinate can change the answer available to a restricted decoder while an invertible change keeps total information fixed. The familiar refinery $(a,b)\mapsto(a\oplus b,b)$ drops optimal one-coordinate log loss from $\ln2$ to zero at one bit of full information. Require `CoversSupport` for finite loss. A zero forecast on a positive event costs infinity. This rejects “unitary means informative” and “contractive means forgetful” as general laws. `P1,Q3,R1–3,I2,S1,S4`

**T3 · Invert the problem. What must be retained for all future questions?** Give a closed system a fair mask $S$ and later $O=X\oplus S$. Right now every mask value has the same posterior for $X$. After the common input $O=0$ the answers differ. A perfect present-day posterior audit can authorize a fatal merge. In linear form $C=[1,0]$ and the coordinate swap expose the discarded second coordinate on the next step. The remedy is to close the tests under pullback by every legal transition. The largest invisible linear subspace is $\bigcap_w\ker(CA_w)$, invariant by appending any first letter to each test. In the finite case the analogous object is the coarsest right congruence in §4. `I6,B1`

**T4 · Demand a certificate in the correct type.** A linear contraction $A$ has energy defect on test columns $V$
$$
R_A(V)=V^*(I-A^*A)V,\qquad R_{BA}(V)=R_A(V)+R_B(AV).
$$
Every isometric completion on those columns must add a Gram matrix $R_A(V)$, so the minimum number of residual linear coordinates is its rank, attained by a spectral Gram factor. This is a column-space statement related to [classical defect dilation](https://arxiv.org/abs/1803.09329). It neither proves reversibility of a bounded recurrent machine nor assigns bits. For example $\operatorname{diag}(3/5,1)$ is injective with positive energy loss along $e_1$. For PCS it is the telescoping WY loss. For a co-isometry it is the norm in the discarded kernel. For posterior **functions on histories** the same formula becomes an exact statistical certificate, as follows.

Let positive weights form $W=\operatorname{diag}(p_i)$, $M$ indicate nonempty code bins and $F$ have rows of tests. Put $P=M(M^\top WM)^{-1}M^\top W$. The Schur complement of $M^\top WM$ in the weighted Gram matrix of $[M,F]$ is
$$
\boxed{R=F^\top W(I-P)F=((I-P)F)^\top W((I-P)F)
=\sum_z\sum_{i<j\in z}\frac{p_i p_j}{p_z}(F_i-F_j)^\top(F_i-F_j).}
$$
Here $F_i$ is a row, $p_z$ the bin mass. The first step uses $P^2=P,\ P^\top W=WP$, the second expands within-bin scatter. Equivalently $R=R_A(W^{1/2}F)$ for $A=(M^\top WM)^{-1/2}M^\top W^{1/2}$. Thus $R=0$ **iff** every test factors through the code. With normalized weights and current posterior rows, the trace is excess squared probability loss. Its zero is precisely the zero of the Shannon gap since the bin mean is the conditional posterior and the gap averages KL to that mean. Its value is not MI. No Gaussian assumption is needed. `S3–4,I1` check the three forms and 5,280 four-sample binary law/encoder cases, including 2,596 positive gaps. The oracle computes $\exp(N I_{\mathrm{nats}})$ by a rational product of count ratios, so all zero comparisons are exact.

**Quantitative version** (`S5`). For normalized weights call the trace $B_2$ and let $m_0$ be the smallest strictly positive bin-posterior entry. On finite support,
$$
B_2\ \le\ I_{\mathrm{nats}}(X;\mathrm{history}\mid\mathrm{code})\ \le\ B_2/m_0 .
$$
For one posterior $p$ and its bin mean $q$, positive $p_i$ implies positive $q_i$. The upper bound follows from $\log t\le t-1$, giving $\mathrm{KL}(p\Vert q)\le\sum_{q_i>0}(p_i-q_i)^2/q_i$. For the lower bound group coordinates where $p_i>q_i$ into a single event. The log-sum inequality bounds full KL below by the binary KL. As a function of the first event probability, binary KL is zero with zero slope at equality and has second derivative $1/[u(1-u)]\ge4$ in the interior. Thus it is at least $2\,\mathrm{TV}^2$ by integration, with endpoints by continuity. Positive and negative deviations each have mass $\mathrm{TV}$, so $\|p-q\|_2^2\le2\,\mathrm{TV}^2$. Average over histories. The oracle brackets $\log R$ for each rational exponential ratio $R\ge1$ using $t=(R-1)/(R+1)$, summing $2t^j/j$ over odd $j$ through 95 and bounding the tail by $2t^{97}/[97(1-t^2)]$. Both sides pass on all 5,280 cases. Rare bins can make the upper bound loose.

For a new known row $f$ of mass $w$ in a bin of previous mass $n$ and mean $\bar f$, the new mean is $(n\bar f+wf)/(n+w)$ and the scatter increment is
$$
\Delta R=\frac{nw}{n+w}(f-\bar f)^\top(f-\bar f).
$$
Substitute the new mean into both terms of the scatter, with zero increment in an empty bin. This is a genuine $O(k^2)$ arithmetic monitor for $k$ chosen outputs and $O(k)$ for trace alone, plus per-bin means, weights and coverage data. A single noisy label is not a known posterior. Unbounded support, rational bit growth and exponentially many required tests have real cost. A newly encountered bin needs coverage review even when its first residual is zero.

**What actually unifies the mathematics?** A map descends through a quotient precisely when it respects the equivalence relation. A contraction admits a Gram defect. A posterior projection is a particular contraction for which zero defect has statistical meaning. Schur elimination and WY manipulate particular linear maps. Spinors quotient an unobservable gauge and fail on the zero ray. An orthogonal memory complement is safe only against the future writes it survives. There is no identity equating volume loss, rank and Shannon loss. These are the exact bridges and the limits of the shared skeleton.

### Future-back inversion

Assume a 2031 system really achieves the requested performance on a stated family. The shared design assumption worth discarding is **that one can choose a convenient state geometry first and infer from its stability which distinctions the task can afford to forget**. RoPE supplies coordinates, RMSNorm controls an aggregate scale, AdamW and Muon choose parameter updates, and attention or a recurrent block chooses transport and access. None of those choices alone specifies the set of future questions. The same gap remains in a raw LLG contraction, a WY factorization and a shared invariant hub. This is a design critique, not a theorem that all implementations literally use one state or that either optimizer forbids protected memory.

Work backwards from the continuations that must still be answered after a quantizer, a readout or a sensor action. Compute the minimum state that must be persistent **at the available precision**. Train or compile the rest as a contracting computation, and read through a separate terminal map. Require a fallback wherever the support or budget certificate fails. The next section turns that inversion into a tight bound.

## §4 The upgraded object · A task quotient with minimum protected memory

### 4.1 Bare specification

Fix a finite alphabet $\Sigma$ of complete events, a start history, and required outputs $b(h)$ on histories. For restricted supports, include an absorbing invalid-prefix symbol as an output if rejection is required. Include time, phase, query order and interventions when observable. For probabilistic tasks $b$ may include the entire target posterior and the next observation law under each allowed action. This is a specified controlled law, not a causal law inferred from passive logs. Keep future prefixes with zero likelihood separate from those with defined positive conditional probabilities. For pure input/output tasks a deterministic output suffices.

Define
$$
h\sim h'\ \Longleftrightarrow\ b(hw)=b(h'w)\ \text{for every }w\in\Sigma^*,\qquad
Q=\Sigma^*/{\sim},\quad T_a[h]=[ha].
$$

**Universal property** (`B1,I6`). The empty suffix recovers $b$. Prepending a letter to a suffix proves that $T_a$ is well-defined. Any exact deterministic implementation maps equal states to equal responses to every continuation. Consequently there is a unique surjective map from its reachable states onto $Q$ preserving the start state, transitions and outputs. Conversely $Q$ implements $b$. This proves minimality and uniqueness up to relabeling at minimum size. For a finite reference machine with $n$ states, refine current output classes by successor-class tuples until stable. Induction gives equality on all tests of length up to iteration $k$, and at most $n-1$ strict refinements on $n$ states. Thus a finite set of distinguishing suffixes suffices for the Schur test. If an existing code must also be reproduced, include it in $b$. This is deterministic minimization, distinct from fitting a finite probe dataset.

### 4.2 A precision-dependent realization theorem

Suppose $Q$ is finite, all its states reachable. Use **one object**, a deterministic realization with an autonomous protected coordinate and a contracting workspace over it,
$$
(c,w)\xrightarrow{\ a\ }\big(g_a(c),f_{a,c}(w)\big),\qquad
w\in\{0,\ldots,L\}^m,\quad
\|f_{a,c}(w)-f_{a,c}(v)\|_\infty\le q\|w-v\|_\infty .
$$
Require the inequality on reachable pairs with the same $c$ and common input. It concerns the **implemented integer function**, $L\ge1$, $0<q<1$. Grids may be translated and uniformly rescaled. Protected updates can overwrite or permute, and protected storage includes every accessible persistent flag, variable scale, clock and side cache. The output can depend on both coordinates. Count state-dependent routing inside the update. Dimension $m$ may be any finite number. No auxiliary history is supplied at readout. Preprocessing and the output table may be expensive.

Define two sequences, deliberately in opposite roles,
$$
E_0={=},\quad s E_{j+1} t\ \Longleftrightarrow\ \forall a,\ T_a s\ E_j\ T_a t,
\qquad d_0=L,\quad d_{j+1}=\lfloor qd_j\rfloor,\quad H=\min\{j:d_j=0\}.
$$
$E_j$ means equality of the **resulting minimal states** after every length-$j$ word. This follows by induction. These equivalences coarsen monotonically, each is transition stable, and the first unchanged one is final. They stabilize after at most $|Q|-1$ strict merges. Identical current outputs alone do not justify a merge, and the $E_j$ test deliberately allows different current outputs in the same protected class.

**Theorem** (`B1–B5`). The minimum protected alphabet is $Q/E_H$, up to relabeling. Its minimum fixed-length bit count is $\lceil\log_2|Q/E_H|\rceil$. The bound is attained with exactly $|Q|$ reachable joint states. A sufficient number of transient words is
$$
m=\sum_{j=0}^{H-1}\lceil\log_2 b_j\rceil,\qquad
b_j=\max_{B\in Q/E_{j+1}}\#\{A\in Q/E_j:A\subseteq B\}.
$$

**Lower bound.** Take two reachable states of one implementation with the same protected value. On any common word, their protected coordinates stay equal by autonomy. Their initial workspace distance in grid units is at most $L$. Integrality forces distances at most $d_j$ by induction. After $H$ steps the joint states agree for every such word. By the universal property their starting task states were $E_H$-equivalent. Therefore each reachable protected value determines exactly one $E_H$ class, and every class occurs. This gives a surjection respecting transitions. At the minimum it is a bijection.

**Construction.** Carry $c=[s]_{E_H}$. Within each parent $E_{j+1}$ class number its $E_j$ children by binary strings of width $\lceil\log_2 b_j\rceil$. Store the child index of $s$ at level $j$ using coordinate values $0$ and $d_{H-1-j}$. The protected root and the nested indices recover $s$ uniquely. Compute $g_a([s])=[T_a s]_{E_H}$ and the next indices of $T_a s$. The new child at level $j$ is already determined by the old parent at $j+1$ and $a$, since $T_a E_{j+1}\subseteq E_j$ in the sense of related pairs. This gives an explicit table implementation with no dependence of the root on the transient input.

For distinct states in one root class, let $k$ be the first level at which they agree. The largest differing coordinate is exactly $d_{H-k}$ since they have the same parent and different children at level $k-1$, and all finer indices use smaller scales. Their successors agree by level $k-1$, so their new distance is at most $d_{H-k+1}\le q d_{H-k}$. This proves contraction, equality of the realized behavior for all words and simultaneous attainment of the minimal reachable joint count. It constructs functions on the reachable code. No extension to arbitrary corrupted words is presumed.

**Width qualification.** This minimizes protected states, not total parameter bytes or transient width. A useful necessary width test at the optimum uses $s_1=1,\ s_{k+1}=\lceil s_k/q\rceil$. Inside one protected class, different $E_{k-1}$ classes can be distinguished as states after some $k-1$ inputs. Their starting grid separation is at least $s_k$ by running the contraction inequality backward. Partition each coordinate into bins of $s_k$ adjacent levels. There can be at most $(1+\lfloor L/s_k\rfloor)^m$ such classes per root. `B5` checks both construction and packing. For $L=2,q=3/4$ the exact distance sequence $2,1,0$ already reaches zero while $2q^2>1$. Dropping the floors loses sharpness.

An alternative shift implementation stores the most recent $H$ **previous protected class, event** pairs, plus blank padding, with age-$j$ symbols encoded by binary coordinates of separation $d_j$. Insertions depend only on $(c,a)$, older symbols shift to smaller separations. Once full, replay the $H$ events from any member of the oldest recorded root class. Earlier use the start state. The current class alone may be insufficient to replay a past word. On states $0,1,2$, letters $(1,2,2)$ and $(0,0,0)$, $E_1$ groups 1 and 2. Applying the first letter to 0 or 1 gives the same current class but different states. `B3` checks this alternative and the ambiguity.

### 4.3 What the bound costs on an exact test

For $q=1/2$, $H=b$ on signed $b$-bit grids of span $2^b-1$ and on the symmetric A8 grid of span 254 for $b=8$. W4 refers to weights and alone says nothing about the state span. Consider
$$
T_{u,a}(p,x_1,\ldots,x_n)=(p\oplus u,x_2,\ldots,x_n,a),\qquad b(s)=p\oplus x_1
$$
for independent input bits $u,a$. All states are reachable. Different parity is exposed after $n$ common pushes, while equal parity and different $x_i$ are exposed after $i-1$. Thus this machine is minimal. After $j$ pushes only parity and the original tail beginning at $x_{j+1}$ can differ. Exactly
$$
|Q/E_j|=2^{1+\max(n-j,0)}.
$$
At $n=12$ protect parity plus the newest four bits on A8. On Q1.15 protect only parity. With $h=\min(n,b)$, encode $(x_h,\ldots,x_1)$ as $-2^{b-1-k}$ times the bit at age $k=0,\ldots,h-1$ in signed integer units. Insert the oldest protected tail bit or new $a$ if no tail, shift remaining words right by one and discard the oldest. All shifted words are even. Weight codes for copying and exact shifts can be small integers. The protected XOR and routing are digital operations. This is not a learned W4 network result.

The A8 obstruction at four protected bits is absolute under the contract, even with arbitrarily many extra transient coordinates. A pair differing only at $x_9$ already defeats the tempting $E_9$ merger after eight zero pushes. A fully digital 13-bit register is a smaller **total storage** null for this toy and answers it exactly. The theorem prices a specified contraction requirement. It promises no automatic storage advantage. `B4` checks every state and both input bits at both precisions. `B1–B3,B5` separately exhaust all 729 two-letter three-state transition tables, 5,832 binary-output choices and a direct enumeration of the five possible set partitions at horizon two. For the transition tables viewed with states distinguished, the minimum class-count census is 57, 168 and 504 for one, two and three protected values respectively.

### 4.4 Minimal impossibility walls and architectural consequences

* **All-state contraction.** One protected class is possible exactly when **every** word of length $H$ resets the task machine, possibly to different states for different words. A single synchronizing word does not suffice. In unrestricted depth, a nonmerging pair can sustain a cycle in the finite graph of distinct pairs. Following the cycle contradicts strict contraction with positive separation. Real-map contraction before rounding does not imply the integer hypothesis. Rounding $3x/4$ fixes both 0 and 1 on the integer grid. A hidden analog bypass, external clock or workspace-to-protected write invalidates the lower bound unless incorporated in the model.
* **Reversibility.** A finite permutation update descends through a surjective coding to a surjection, hence a permutation of finite $Q$. A task with genuine resets cannot be realized solely by permutations on a fixed finite reachable closed state. With the symbol known, the least single-step exported tag alphabet for injectivity of $s\mapsto(T_a s,\text{tag})$ is $\max_t |T_a^{-1}(t)|$, by numbering each preimage. Such garbage must leave or accumulate if full reversal is required. Lossless task inference permits discarding it. `B3`
* **Grounding and infinite index.** A fair latent fault $X$ with conditionally independent observations and $\Pr(1\mid X=1)=2/3,\Pr(1\mid X=0)=1/3$ has posterior $2^n/(1+2^n)$ after $n$ ones. All are distinct although $I(X;O_{1:n})\le1$ bit. Even exact MAP with ties going to 0 needs unbounded states. After histories $1^m,1^n$ with $m<n$, append $0^m$ for a tie vs strict majority. `I6` checks the rational odds. No universal lossless finite-word all-length architecture follows from bounded task MI.
* **Compute.** For a fixed finite machine, table lookup or a fixed-size implementation has constant carried state and work per event as sequence length grows for fixed loop depth. Transition tables may be exponential in the underlying problem size. Exact rational arithmetic may need growing words. A full raw audit trail costs linear storage unless externalized or replaced by a proved sufficient statistic. The theorem certifies no automatic training, hardware latency or natural-language generalization.

**Three simultaneous uses.** First, token memory gets a minimum persistent budget, while internal refinement can contract within a protected class and use a one-time exit. Second, low-bit compilation gets integer transition tests, a finite-width obstruction and a counterexample generator. Checking a closed transition table with its initialization and output proves correctness by induction at $4\times$ and every further length **on that specified task**. Third, modality docking and telemetry get a criterion for retaining phase, handedness and action-conditioned fault distinctions. Test future rows before accepting a proposed quotient. A nonzero Schur residual supplies a conflicting pair and a distinguishing continuation. A new observation can update the protected state, a closed loop can improve a restricted decoder, and a hard support miss can trigger an explicit fallback. These are uses of the same transition and observation contract.


### 4.5 A joined falsifier on four states

`B6` couples orientation, grounding and finite recurrent storage in one test. A sensor frame $R_S=\operatorname{diag}((-1)^S,1)$ carries a fair mask $S$ independent of a fair fault $X$. An arbitrary string of idle ticks precedes the observation $O=X\oplus S$. A one-sided orientation sign retains $S$. Two-sided Gram data reduce both frames to $I$. States are pending 0, pending 1, settled 0 and settled 1. Their fault probabilities are $(1/2,1/2,0,1)$. Idle acts identically, observation $o$ sends pending $s$ to settled $s\oplus o$, and settled states absorb further events.

A code merging just the two pending states has zero current posterior residual. For either observation suffix the rows become opposite point masses, giving normalized trace $1/2$ at equal weights and a one-bit gap if only $O$ remains. The one-sided code gives zero residual for both suffixes. All four states are distinguishable. Idle prevents any merger at any finite $H$, so **two protected bits** are necessary and sufficient if the machine must remember both mode and result. An external mode flag would have to be charged. A long sequence of contracting internal loops cannot repair the discarded sign.

## §5 Handoff to Round 3

### 5.1 CPU results and the next falsifiers

**Completed here.** Python 3.14.8, CPU only. Three isolated runs returned **222,940 successful predicate calls in 41 groups per run**, 2,972 identical bytes. The count includes repeated transition and error checks, not independent theorems or samples. Static AST inspection found zero bare assertions, float/complex literals, corresponding casts or true-division operators. Standard-library imports only. Gaussian rationals use exact pairs. [JSON](ROUND2_ORACLE_OUT.json) SHA-256 `498da5da1b596771549500c59acd23bbd77a48ba6f484f6bf1fe6bba989b3915`.

| Groups | Reproducible test scope |
|---|---|
| `W1–4` | triangular order and defect, noncommutation, cancellation, conditioning through 64, affine rescaling |
| `P1–4,Q1–3` | exact two-ray gains, both poles and changing axes, ODE tangent, solver inequality, parity, normalization and scan seams |
| `R1–3,G1–2,X1` | real factor count witnesses, pulse and timing controls, modal and endpoint calculations, separate exit |
| `M1–4` | fixed-key transport, all sign assignments on fixtures, isotropic and hashed writes, window and rank |
| `I1–6,S1–5,D1–3` | Shannon gap and support, docking, parity, posterior scatter, rank-one update, board and orientation |
| `B1–6` | minimization, synchronizing quotients, integer codes, all delay transitions, 8K trace, rejection branches and orientation channel |

Replay without editing the reference output, from this directory.

```sh
set -eu
export CUDA_VISIBLE_DEVICES=''
out=$(mktemp -d)
python3 -I -B verify_round2_adversarial.py > "$out/plain"
python3 -I -O -B verify_round2_adversarial.py > "$out/opt"
python3 -I -B -W error verify_round2_adversarial.py > "$out/warn"
cmp "$out/plain" "$out/opt"
cmp "$out/plain" "$out/warn"
cmp "$out/plain" ROUND2_ORACLE_OUT.json
sha256sum "$out/plain" "$out/opt" "$out/warn"
```

**Next CPU experiments.** Lock these proposed gates before any accelerator run.

| Gate | Experiment and null | Hard decision |
|---|---|---|
| C1 · integer budget | Independently enumerate 4-state binary transition tables, all 15 partitions, $L=1,2,3,7$, $q=1/2,2/3,3/4$. Compare direct successor-word enumeration, nested codes, and a fully digital lookup. Include nonminimal outputs and every initial state. | Kill the theorem on one exact realization below the bound satisfying all hypotheses, or one invalid constructed transition or distance bound. A rounded $3x/4$ identity on adjacent words must be rejected as noncontracting. |
| C2 · write and rollback | CPU rational $d_k=64,d_v=32,n_h=3$, dyadic real gates, Gaussian-rational phase variants, ragged chunks $1,4,8,16,32,64$. Test duplicate, nearly dependent and zero keys, empty input, single entry decay, tentative branches and rejection. Compare sequential vs WY and homogeneous carry. Repeat with a fully specified integer rounding schedule. | Exact equality for unrounded arithmetic. Any committed token, state, flag, denominator or scale mismatch kills a bit-exact lowering. Report first defect for rounded reassociation, including the $3/5$ control. |
| C3 · support and sensing | Exhaust fair-mask alarm traces with idle, shifted class priors, missing observation, sign reversal and one unseen conflicting context. Compare one-sided vs Gram, raw vs Schur vs extra product feature, full vs omitted action logs. Test old support, then force the new context. | Require zero residual on all declared suffixes, first unseen context flagged before acceptance, the one-bit omitted-action control and the predicted $1/2$ blind scatter in the fair case. Recompute weighted expectations after shifting priors. Kill an exact claim on any miss or any silent unknown reported as certified. |
| C4 · posterior vs geometry | Sweep $r=1/5,1/2,3/4,9/10$, rational phases, stereographic rational pairs on both sides of the cap threshold. Compare Q1.15 and A8 with coefficient-only, activation-only and joint quantization. Measure raw saturation, antipodal failures, sign collisions and top-two margins. | One violation inside the specified cap and arithmetic invalidates the bound. One changed answer kills losslessness even if the bound passes. Outside the cap require the expansion and zero-spinor controls. |

### 5.2 Proposed RTX 3080 Laptop 8 GiB microbenchmarks

**Nothing in this section was run or scheduled.** Keep the live Stage-1B path unchanged. Use one isolated job at a time after its existing gate. Fixed seeds 42/43/44, same examples, tokenization, sample order, initialization policy, update count and stopping rule per comparison. Match trained parameters within 1% and report state bytes, tags, precision, gate count and FLOPs separately. Also compare at equal wall budget when compute differs. Predeclare a 7 GiB peak allocation stop, batch 1 for long decode, gradient accumulation for short training, no silent offload. Report compiler, math mode, kernel version, host transfers and peak allocated/reserved memory. Time device paths after 20 warmups with 100 synchronized repetitions, include median and p95, and separate prefill, decode and rollback. An OOM or unmatched budget is a failed feasibility gate, not an accuracy result.

Use paired held-out differences on identical queries or openings. Report every seed and a paired 95% interval resampling whole independent sequences or opening pairs within seed. Three seeds do not establish a population-level training effect. Freeze the primary metric before looking. Intervals spanning a go threshold are inconclusive. Approximate speed/quality gates and exact token equality have separate verdicts.

| Gate | Matched test | Advance / kill |
|---|---|---|
| G-A · compilation | Compare sequential, current fused real GDP and bounded WY for $64\times32$, three writes, $T=128,512,2048,8192$. Include normalized zero keys, ragged end chunks and branch rollback. Use identical effective coefficients and FP64 reference on scaled fixtures. | Require scaled max errors $\le10^{-11}$ FP64, $\le10^{-5}$ FP32, no verified token/rollback mismatch, and $\ge10\%$ latency or peak-memory saving without regression in the other. Keep the inherited Stage-1B proposal allowance $\le1.60$ ms and $\ge3.3$ emitted tokens/cycle if that path is evaluated. |
| G-B · persistent budget and exit | First implement the delay machine with signed A8 and Q1.15 shifts. Compare all-digital 13-bit carry, minimal protected code, one fewer protected bit, unconstrained rounded recurrence. Then use the local $\sim95$K mod-5 task, same 600-step budget, 1–6 train, 7–10 and 11–16 test. Compare tied exit, separate $U$ plus scale, unrestricted exit and no loop. Train $K=6$, test $K=1,6,8,12,16,24$. | Exhaust all 65,536 delay cases with zero mismatch. Inspect any below-bound success for a bypass. For learned arms require no ID loss above 1 pp and $\ge5$ pp OOD gain vs strongest matched baseline with positive paired lower bound. Kill a universal depth claim on one exact task failure. A smaller residual alone earns nothing. |
| G-C · phase and games | On 12,000 6×6 positions with the same oracle, $\sim1.3$K parameters and $K=8$, compare explicit Cayley, literal zero precession, damping-matched zero precession, color PCS and a conjugate-pair control. Use $\ge500$ paired 8×8 openings per seed, both colors, fixed depth-1 opponent. Match measured kick slope to within 0.01 on validation. Also run §2.5's exact strip and log per-mode gains, sign and quadrature, parity/corner splits. Stress $h\alpha_G\lVert B\rVert=2.5$ separately. | Require the analytic strip signs and identical matched modal gains within $10^{-5}$ in FP32. Advance phase as an empirical feature at $\ge8$ pp paired win gain over both matched controls with positive lower bounds. Kill the claimed large advantage if the upper bound is $\le3$ pp. A coupled positive kick rate kills unconditional stability. Winning alone cannot identify the mechanism. |
| G-D · retrieval | Repeat Task B at $\sim68$K parameters and the actual 8/6 protocol. Then expand key vocabulary, use 1, 8, 32, 64, 128 and 256 live bindings at legal lengths through 8192, query oldest and newest, add same-key revisions, sparse collisions, recency shuffles and independently redrawn decoys. Compare local, dense delta, exact tied realification, real three-factor equivalent, replicated tags, window+tail and cached reference. Include byte-matched and capacity-unmatched ceilings separately. | Require reproduction of 100% original recall and decoy $<10\%$. At claimed exact loads demand zero wrong answers and zero undetected collisions. Kill a general NoPE replacement on one required miss, one verified free-run mismatch, or storage growing beyond contract. Before promoting a language path, require teacher-forced and free-run tests at 1K–8K with raw cache as reference, the upper paired excess $\le0.005$ bpb and full token identity for any lossless label. |
| G-E · timing and precision | Replay same-count aligned, antiphase, jitter and release-time traces with full eight-bit timestamp register, popcount, best real two-channel model, untied phasor, tied overwrite and ordered $SU(2)$. Sweep Q1.15, W8A8, W4A8 with declared scales and accumulation. Separate input timing from release timing. Permute timestamps at fixed counts and use matched iid sparse traces. | Require exact tied/untied controls, off-grid observation rank two, phase error $\le0.1$ rad on nonvanishing aligned probes, and $\ge5$ pp gain over the strongest nonequivalent matched baseline with positive lower bound. Reject a complex-only attribution on disagreement with exact realification. Kill bit-exactness on any mismatch. Report bpb and clipping independently of accuracy. |

### 5.3 Lean 4 targets in dependency order

1. **`TaskQuotient.lean`**. Define total labeled deterministic machines, reachable-state restriction, suffix equivalence, factorization and finite refinement. Use `B1,I6` as counterexample specifications for present-only merging.
2. **`GridMemory.lean`**. Define $E_j$, prove successor compatibility and the clipped integer-distance induction. Prove the protected-state surjection, then the nested binary index construction, packing and delay formula. Instantiate $n=12,H=8,16$. Include the lower bound against arbitrary reachable implementations with unequal redundant state counts. `B2–5`
3. **`PosteriorSchur.lean`**. For finite rational supported rows prove the pair sum, streaming update, zero iff all rows agree per fiber, then transport to the finite real Markov criterion and `sideBudgetEquality`. Keep impossible prefixes and support coverage explicit. Add the four-state orientation example. `I1–3,S3,B6`
4. **`OrderedDefect.lean` and `RayCap.lean`**. Prove the zero-safe $C$ identity, reversal convention, telescoping products and three-real-factor minimality. Prove the exterior-square chord identity, exact closed-cap Lipschitz constant and antipodal witness. Keep flow, Padé and rounding lemmas separate. `W1–4,R1,P1–4,Q1–3`
5. **`Strip.lean`**. Prove the normal paired-power identity and first-arrival coefficient by the single-stay path decomposition. Formalize the six-site signed reversal as a negative control. `G1–2`

Respect distinct receipt toolchains (grounding 4.29.1, LLG 4.33.1, other studies 4.36.0). Port statements explicitly or keep packages separate. Require a clean warnings-as-errors build, no admissions, custom axioms or `native_decide`, transitive audit restricted to `propext`, `Classical.choice` and `Quot.sound`, kernel replay one module per process, plus a rejected false statement. None of these new modules is claimed as checked.

**Round 3 priority.** Attack the protected-state lower bound first. A valid counterexample must exhibit the whole reachable state and every input-dependent auxiliary channel. If it survives, measure the width and cost of realizing the correct quotient against the small digital null. Retain PCS only where the cap, phase and readout tests justify it.

