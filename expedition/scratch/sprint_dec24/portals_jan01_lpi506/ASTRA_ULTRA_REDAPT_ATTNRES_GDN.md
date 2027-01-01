# LPI-506 · Looped depth, protected updates and recurrent precision

**Phase 1 · Mathematical discovery · N4 × M2 · 1 January 2027**

**Decision.** Use a masked depth reader, measure whether the desired change survives the Pass‑1 constraint, then check the *realized* low-precision computation against task margins. Even if later passes account for 100% of the core loss decrease, a changed exit head can lower Pass‑1 agreement. A normal-range exponential can coexist with an erased state update. Three extra task wins can occur with a contractive recurrence.

**Evidence boundary.** The proofs below give exact criteria for stated models. The named experiments supply observations. No checkpoint Jacobians, paired Ajax token traces, compiler pass timings or GPU measurements were supplied. The [CPU checks](astra_lpi506.py) and [machine-readable results](astra_lpi506_receipt.json) include a run of the cached ReDAPT reader and distillation code on synthetic tensors. N4's Probe A/B programs were absent from `raw_t0/n4`. The independent probes here disclose their inputs.

## PROVED_EXACT

### A1 · The common operator and its precise boundary

At a single token let $X=[x_1,\dots,x_n]$, $f_\epsilon(x)=x/\sqrt{\|x\|^2/d+\epsilon}$, $F_{i:}=f_\epsilon(x_i)^\top$. For a permitted source set $S$ define
$$
 z_i=u^\top f_\epsilon(x_i)+b_i,\qquad
 (Z,N)=\sum_{i\in S} e^{z_i}(1,x_i),\qquad \mathcal R=N/Z,\quad Z>0 .
$$
Both readers normalize **keys** and mix **raw values**. They differ in the admissible scores and the graph generating $S$.

| Feature | Block AttnRes | ReDAPT LoopRes |
|---|---|---|
| Direction and offset | Learned pseudo-query times RMS scale, $b_i=0$ | $u=g\odot c,\ b_i=k_i^\top q$. Learned source keys. Branch and pass specific $q,c$, branch scale shared across passes, independent final reader |
| Sources | Embedding, completed block sums, current partial sum when available. Full AttnRes instead exposes individual updates | Prelude $h$, two completed blocks of the previous pass if present, completed current blocks, optional running branch sum |
| Computation | Earlier blocks generally remain visible | Two middle blocks with weights tied across visits. After three visits the coda reads $h,B_{2,1},B_{2,2},B_{3,1},B_{3,2}$. $B_1$ acts through $B_2$ |
| Conversion | A content-only read on the specified slots | $q=c=0,\ g=1$ gives a mean over the **available** slots. Even one visit changes the original network |

Sources are [AttnRes equations 2–4](https://arxiv.org/pdf/2603.15031#page=4), [block pseudocode, lines 53–90](raw_t0/n4/p4_kimi/siblings/Attention-Residuals_README.md), [ReDAPT App. B.1, Eq. 16](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=19) and [reference model, lines 28–94, 147–193](raw_t0/triad/redapt_redapt_model.py). The paper uses $\epsilon=10^{-6}$ and separate decoding caches per visit. The reference reads the model's epsilon, recomputes prefixes, mixes in FP32 and casts back. Algebraic equality does not promise bit equality.

**Equivalence theorem.** On the same ordered slots with the same epsilon, put $C_n=I-\mathbf1\mathbf1^\top/n$. A content-only direction $w$ gives identical weights iff
$$
 C_n F(w-u)=C_n b .
$$
Indeed, ratios of softmax weights recover every logit difference. Stack these linear systems over tokens sharing $w$ to test whether position bias can be absorbed on a data set. For a *single output* equality only requires the weight difference to lie in $\ker\begin{bmatrix}\mathbf1^\top\\X\end{bmatrix}$ (vertical stacking). Affine independence makes the two tests coincide.

For fixed slot keys and arbitrary independent source vectors, $n\ge2$, equality of the **read functions** requires constant $b$ and $w=u$. Set every source but $i$ to zero. The coefficient of the remaining nonzero $x$ must agree. Let $x\to0$ to get $e^{b_i}/\sum e^{b_j}=1/n$ for every $i$. Vary $x$ again to identify the direction. Sufficiency follows by cancelling the common bias. Different visible sets also fail the universal test by varying an omitted value. Thus an exact implementation of the biased read uses a source mask and augmented keys $(f_\epsilon(x_i),k_i)$ with query $(u,q)$, without re-normalizing the concatenation. It must also match block construction and weight tying to implement the network.

**Projective composition.** Cache each disjoint group's $(Z,N)$ and add before division. A stable implementation stores $(m,\bar Z,\bar N)$ with $m=\max z_i$, rescales each pair by $e^{m_i-\max_j m_j}$, then adds. An empty group contributes zero. Averaging independently normalized streams loses their mass ratio.

For a fixed common group and independently swapped groups $X_a,Y_b$, every homogeneous coordinate satisfies $S_{11}=S_{10}+S_{01}-S_{00}$. Subtract $r_{00}$ times the denominator identity from the numerator identity to get [ReDAPT Eq. 13](raw_t0/triad/arxiv_2612.44397v1.txt)
$$
 r_{11}-r_{00}=\frac{Z_{10}}{Z_{11}}(r_{10}-r_{00})
              +\frac{Z_{01}}{Z_{11}}(r_{01}-r_{00}).
$$
The coefficients sum to $1+Z_{00}/Z_{11}>1$. They must use a common exponential scale. A query recomputed from both groups need not satisfy the identity. Eq. 5 likewise gives $r_3-r_2=\alpha_3(\mu_3-\bar r)-\alpha_1(\mu_1-\bar r)$ with common $h,B_2$. The substitutions can cancel or oppose each other at any activation norm ratio.

**No guaranteed synergy.** In App. A.4, $G_{ab}$ is the *loss increase on restoring* the SFT use of pass two along selected paths. For $e_{ab}=\log p_{ab}-\log q$, $D=e_{10}-e_{00}$, $V=e_{01}-e_{00}$, $H=e_{11}-e_{00}-D-V$, expansion in the paper's weighted norm gives
$$
 G_{11}-G_{10}-G_{01}=2\langle D,V\rangle_b+
 \langle H,2(e_{00}+D+V)+H\rangle_b .
$$
Positivity of this entire expression is necessary and sufficient. Even cosine 1 fails. Take a uniform read of $0,3a,3b$, head logits $((a+b)\log9,0)$, behavior $(.99,.01)$, $T^+=(1,1)/2,\ T^-=(9801,1)/9802,\ \alpha=2$. Then $q=p_{00}=(.5,.5)$, $D=V$ and the interaction is **−0.1390184**. No nonlinear coda is needed. The reported positive sign on 64/64 trajectories per scale is informative and must be remeasured after projection.

Eq. 15 follows by the TV triangle inequality and convexity. A mixture of intact and separate paths with weights fixed over 16 prefixes per problem misses at least $[J_i-\max(D_i,V_i)]_+$ in problem-mean TV, using the three distances from intact. The reported aggregate 34.0% / 35.9% applies to that class. Prefix-dependent weights admit the weaker $[J_i-D_i-V_i]_+$ from these three averages, positive on 55/500 and 85/500 problems. With per-prefix distances, average the per-prefix bound instead.

### A2 · What OPD can identify

For each cached row $x$ use the rollout student's top 16 plus the pooled tail, $m_x=\sum_K b_x$, reward $r=\log T^+-\log T^-$ on $K$, $r_\bot=0$, and $q\propto b\exp(r/\alpha)$, $\alpha=2$. The cache freezes prefixes, IDs, weights and targets. On $N$ supervised rows set $W_{xv,xv}=\alpha b_x(v)/(N m_x)$. The loss is $\tfrac12\|W^{1/2}(\log p-\log q)\|^2$. Work on positive, unclamped cells. [Reference lines 21–36, 62–79, 97–101](raw_t0/triad/redapt_redapt_distillation.py) sum omitted probabilities directly, floor nonempty tail mass at $10^{-8}$, renormalize and floor student logs at $10^{-30}$. Remove an empty tail. At clamps use the actual piecewise derivative.

**First-cache signal theorem.** At $p=b$, with full token behavior probabilities $b_j^{\mathrm{full}}$, logits $l_j$, bucket $a(j)$ and $\bar r=\sum_v b(v)r(v)$, the negative derivative of the *single-row* loss is
$$
 -\partial_{l_j}\ell=\frac{b_j^{\mathrm{full}}}{m_x}\big(r_{a(j)}-\bar r\big).
$$
To prove it, insert $\log q-\log b=r/\alpha-\log Z_q$. The common term vanishes since $\sum_v dp_v=0$. Differentiating the bucket sums of softmax gives the formula. Every redistribution within the tail at fixed mass is invisible, even at perfect conditioning. The top-16 set can change at the next refresh. For bounded centered reward and appreciable $m_x$, a rare token gets small direct signal. Demonstration CE gives $1-p_j$ on its labeled logit and can supply previously unseen prefixes. **Both objectives backpropagate through every visit.** At initialization the derivative of the read with respect to $q$ is $\sum_i \pi_i(x_i-\mathcal R)k_i^\top$, generally nonzero even when $q=c=0$.

Agreement of anchors does not even force agreement of the tilted optimum. For $b=T^+=(3/5,2/5)$, $T^-=(24/25,1/25)$, both anchors choose token 1. Tilted odds $q_2/q_1=(2/3)\sqrt{(2/3)24}=8/3$ choose token 2. This binary full-support example establishes a competing mechanism, without attributing any particular observed error to it.

**Exact finite-budget criterion for the tangent experiment.** At a checkpoint put
$$
 J=W^{1/2}\partial_\theta\log p,\qquad y=W^{1/2}(\log q-\log p).
$$
Let columns of $N_1$ orthonormally span the permitted displacement space, identity without constraints. Write the thin positive SVD $B=JN_1=U\Sigma V^\top,\ c=U^\top y,\ y_\perp=(I-UU^\top)y$. Starting at zero, take $k$ plain gradient steps of size $s$ on $\frac12\|Bh-y\|^2$. The loss is at most $\delta$ **if and only if**
$$
 \boxed{\ \|y_\perp\|^2+\sum_i(1-s\sigma_i^2)^{2k}c_i^2\le2\delta\ } . \tag{A}
$$
Each left residual coordinate multiplies by $1-s\sigma_i^2$ per step. Orthogonal coordinates never move. This proves both directions. Convergence to the floor for every target requires and suffices that $0<s<2/\sigma_{\max}^2$ for nonzero $B$. For a given target only excited modes count. Along the sequence the first term measures inaccessible signal, the sum measures slow or unstable fitting. Identical spectra can give immediate success or no progress by rotating $y$.

An optimizer-independent radius test is also exact for the linear model. The least displacement reaching the floor has squared norm $\sum c_i^2/\sigma_i^2$. If a smaller radius $R>0$ is imposed, choose $\lambda>0$ satisfying $\sum \sigma_i^2 c_i^2/(\sigma_i^2+\lambda)^2=R^2$. The best attainable squared residual is $\|y_\perp\|^2+\sum[\lambda c_i/(\sigma_i^2+\lambda)]^2$. This follows by diagonalizing the Lagrange equations, with a unique positive multiplier by monotonicity. At radius zero use $\|y\|^2$.

**Normalization correction.** At $p=b$, each row block of $J$ has unit left null vector $\sqrt b$ since $\sum dp=0$. Its component of $y$ is $-\sqrt{\alpha/(Nm_x)}\,\mathrm{KL}(b\|q)$. Even full tangent rank leaves at least $\sum_x\alpha\,\mathrm{KL}(b_x\|q_x)^2/(Nm_x)$ squared residual. Subtract this known normal component before calling a large floor a representation failure. This obstruction is local. Nonlinear probabilities can reach $q$.

**Why spectra cannot determine benchmark accuracy.** Hold the entire training cache, $J,y$ and every update fixed while changing a feature that is zero on all cached prefixes and controls the winning token on held-out prefixes. The spectra and training histories coincide, yet every held-out decision can reverse. Even on cache the tail can hide distinctions. Conversely, with a fixed readout and a specified binary decision one needs the *signed margin*, not the training singular values. For a continuous logit gap $m$ differentiable along the update segment, the exact new gap is $m+\int_0^1\nabla m(\theta+td)^\top d\,dt$ under the usual fundamental theorem of calculus hypotheses. A unique winner stays strictly ahead iff all its pairwise gaps remain positive. At equality use the actual tie rule. The experiments use clipped AdamW, multiple caches, sampling and sequence-level grading. Eq. A gives a falsifiable diagnostic for a frozen block. The published percentages alone cannot determine its terms.

### A3 · Schur protection, fixed points and variance

**Name the observable first.** In [App. A.2–A.3](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=16), the use-one negative gradient of the final cached loss is
$g_1=U_1^\top J_2^\top w_2$, where $U_1=\partial_W B_1$, $J_2=\partial_{B_1} B_2$ and $w_2=(R_2^\top+J_3^\top R_3^\top)(-\nabla_p F)$. Table 7 measures **argmax agreement at an early exit**. These are different functions.

For constraints $Ad=0$, a proposed displacement $d_0$ and metric $M\succ0$, the unique nearest feasible displacement is
$$
 d=P_M d_0,\qquad P_M=I-M^{-1}A^\top(AM^{-1}A^\top)^\dagger A . \tag{S}
$$
Stationarity of the distance problem gives $M(d-d_0)+A^\top\lambda=0$. Substitution gives the Schur system, consistent even for redundant rows since $\operatorname{im}(AM^{-1}A^\top)=\operatorname{im} A$. This proves feasibility and uniqueness. For a layer with protected input columns $X_1$, Frobenius distance gives $\Delta W=\Delta W_0(I-X_1 X_1^\dagger)$. A full row-rank $X_1$ leaves no change to that layer. A ridge inverse generally leaks.

| Rows of $A$ | Guaranteed | Missing |
|---|---|---|
| $g_1^\top$ | Zero first-order contribution of use one to that scalar loss | Other loss directions, state, early predictions |
| $U_1$ | $dB_1=0$ to first order and thus $g_1^\top d=0$ on those inputs | Curvature and all unprotected paths |
| Derivatives of Pass‑1 centered logits over all changing parameters | First-order distribution preservation at those exits | Arbitrary finite steps and unseen prefixes |
| Exact equality on **every** changed affine call, on its original Pass‑1 inputs, with other paths identical | Exact Pass‑1 forward equality on the protected computation | Examples outside that computation, rounding changes, later fixed points |

The last row follows by induction in topological order, including all positions, biases, routing, recurrent caches, norms and the exit head. Each changed map gets exactly its old input and returns its old value. Alternatively evaluate a frozen Pass‑1 path, including the exit reader, and gate sidecars on only at later visits. That changes the parameter-sharing experiment and should be labeled. With identical tie handling, keeping each original winner is sufficient for zero agreement change. **Exact distribution equality** iff each new logit vector differs only by a scalar shift. For a smooth protected margin with derivative annihilated and Hessian norm bounded by $L_j$ throughout the segment, its drop is at most $L_j\|d\|^2/2$ by Taylor integration. Require slack also for approximate solves and casts. At a routing discontinuity replay the computation.

**What 100% requires.** Let $L_S$ use updated cores only at visits in $S$, all other parameters fixed to the same reference, $I=L_\emptyset-L_{123}>0$, $a_S=L_S-L_{S\cup\{1\}}$. The six orders have four possible predecessor sets for use one, so
$$
 \lambda_{\min}=1-\max_{S\subseteq\{2,3\}}a_S/I .
$$
Thus equality to 1 iff the maximum is zero. Zero first-pass contribution in *every* ordering iff all four edges vanish. Exact $B_1$ preservation suffices. With $I=0$ the fraction is undefined, and with all $a_S<0$ it exceeds one. A zero inner product leaves the paper's norm ratio $\|g_1\|/\|g_2+g_3\|$ unchanged. Even if the restricted gradient vanishes, Theorem A.2 at $\tau=0$ retains a $\sqrt3\,\epsilon/(1-3\epsilon/2)$ subtraction. Here $\epsilon=L/\langle\sum_s g_s,d\rangle$ with positive denominator and $\epsilon<2/3$. Indeed if $\nabla f$ on the paper's unit cube of per-visit displacement multipliers is $L$-Lipschitz and $g_1^\top d=0$, integration gives $|a_S|\le L\int_0^1\sqrt{|S|+t^2}\,dt$. It does not give zero. The four vanishing edges alone do not imply the sign of Eq. 14, which intervenes on **pass two**.

**Projection cost theorem.** In Euclidean coordinates let $P=N_1N_1^\top$, $K=JJ^\top$, $K_P=JPJ^\top$. Whiten by $M^{1/2}$ for the metric version. With $\Pi$ denoting an orthogonal image projector, the exact increase in best squared residual is
$$
 \|(\Pi_J-\Pi_{JN_1})y\|^2 .
$$
The images are nested, so this is Pythagoras. The fitted cache prediction is unchanged for this target iff the expression vanishes, for every target iff the ranks agree, equivalently $\operatorname{row}J\cap\operatorname{row}A=\{0\}$ by comparing the null spaces of $J^\top$ and $PJ^\top$. The minimum-norm **parameter** solution is unchanged for this target iff $AJ^\dagger y=0$. On the feasible subspace, a projected gradient fixed point only requires $P\nabla F=0$, permitting nonzero normal gradients.

For unchanged rank, on $\operatorname{im}J$ set $S=K^{-1/2}K_P K^{-1/2}$. Then $0\prec S\preceq I$. The largest ratio of squared minimum displacement costs over nonzero attainable predictions is
$$
 \sup_z \frac{z^\top K_P^\dagger z}{z^\top K^\dagger z}
 =\lambda_{\min}(S)^{-1}.
$$
This is the Rayleigh quotient after whitening. It can diverge as the rows approach alignment. Under isotropic target noise of variance $\nu^2$, minimum-norm parameter variance traces are $\nu^2\operatorname{tr}K^\dagger$ and $\nu^2\operatorname{tr}K_P^\dagger$. Inversion reverses order on the common image. **Preserving every fitted target and avoiding any increase in this trace holds iff $JP=J$**, equivalently $JA^\top=0$. Equality forces $K=K_P$ and $J(I-P)J^\top=0$. In contrast, merely projecting a raw random displacement reduces or preserves its total Euclidean variance since $\operatorname{tr}(P\Sigma P)\le\operatorname{tr}\Sigma$. It can rotate noise into a previously quiet observable. These are different variance questions.

For $A=(1,0), J=(1,0.1)$, prediction rank survives and the refit variance ratio is **101**. For $J=I_2,y=(1,1)$, the protected fit misses one full squared unit. Even a contractive *state* fixed point can move. In $B_s=a+b B_{s-1},\ B_0=0$, fixing $a=1$ freezes Pass 1 exactly, while $b:1/2\to3/4$ moves $B_\infty:2\to4$. Under a new contraction the old fixed point $B_*$ persists iff $F_{\mathrm{new}}(B_*)=B_*$. ReDAPT itself runs a finite number of pass-dependent steps.

### B1 · One law from a stored update to a recurrent decision

Fix a prefix, active branches, rounding sites and format. Use $p$ for **fraction** bits. Round to nearest, ties to even (RNE), with no saturation, overflow or flush unless explicitly modeled. For a representable interior weight $w$ and nearest distinct neighbors $w^-,w^+$, define $h_-=(w-w^-)/2,\ h_+=(w^+-w)/2$.

**Cell test.** For an effective update $\eta d$,
$$
 Q(w+\eta d)=w\quad\Longleftrightarrow\quad
 -h_-<\eta d<h_+\quad\text{or a boundary tie won by }w . \tag{U}
$$
This is the Voronoi cell of $w$. If the master value is $w_* \ne Q(w_*)=w$, replace $\eta d$ by $w_*-w+\eta d$. Model any intermediate addition rounding separately. At normal magnitudes in binade $e=\lfloor\log_2|w|\rfloor$, spacing is $2^{e-p}$ except across a binade boundary. At $+1$ BF16's half-gaps down/up are $2^{-9},2^{-8}$. A normal-range relative error bound is $u_p=2^{-p-1}$. E4M3FN has $p=3,\ u=1/16$, normal range $[2^{-6},448]$, minimum subnormal $2^{-9}$ [FP8 formats, Table 1](https://arxiv.org/pdf/2209.05433#page=3). BF16 has $p=7,\ u=1/256$, minimum normal $2^{-126}$, minimum subnormal $2^{-133}$.

W4A16 g128 specifies a group quantizer, **no floating mantissa**. For a fixed symmetric grid $s_g\mathbb Z$ clipped to the chosen codebook the interior half-gap is $s_g/2$, with unbounded outer cells under saturation. Act-order, GPTQ compensation, rescaling and refitting couple coordinates. Compare decoded tensors from actual builds. For an adapter beside a quantized base measure incremental response versus the *same* decoded base and separately account for the base error.

The exact erased fraction over nonzero updates is the empirical mean of (U). For continuous random $d$ with conditional CDF $F_w$ and positive $\eta$, the expectation is $\mathbb E_w[F_w(h_+/\eta)-F_w(-h_-/\eta)]$ for represented bases. An optimizer learning rate is neither a relative Frobenius norm nor the per-coordinate step after LoRA composition. Sidecars avoid weight-grid absorption but the activation sum or later state store can still erase the result.

**Transport.** Use key-by-value state $X_t$, transposing the FlashKDA external layout. Define
$$
 D_t=\operatorname{diag}(\alpha_{tj}),\quad
 M_t=(I-\beta_t k_t k_t^\top)D_t,\quad
 X_t=M_t X_{t-1}+B_t,\quad B_t=\beta_t k_t v_t^\top,\quad o_t=X_t^\top q_t .
$$
Here $0<\alpha_{tj}\le1$. GatedDeltaNet has scalar decay per head, KDA can decay per key channel. The order matters because $D_t$ need not commute with $k_t k_t^\top$. See the [Qwen3.5 reference, lines 470–483 and 556–667](https://github.com/huggingface/transformers/blob/main/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L470-L483) and [FlashKDA test reference, lines 206–246](raw_t0/flashkda/repo/tests/torch_ref.py).

Let hats denote the deployed candidate. Compute its inputs from its actual decoded weights, e.g. $\widehat W=Q_p(W+\eta d)$ versus ideal $W+\eta d$. Define $\xi_t$ as the residual of the implemented step against the hatted real recurrence, including arithmetic or state casts. For $E_t=\widehat X_t-X_t$, $\widehat\Phi_{C:i+1}=\widehat M_C\cdots\widehat M_{i+1}$ (empty product $I$),
$$
 \boxed{E_C=\widehat\Phi_{C:1}E_0+
 \sum_{i=1}^C\widehat\Phi_{C:i+1}
 [(\widehat M_i-M_i)X_{i-1}+\widehat B_i-B_i+\xi_i].} \tag{T}
$$
Subtract the two transitions and iterate. This identity is exact even for correlated data-dependent errors. For a fused implementation use the same identity at chunk boundaries or the explicit defect below. The output difference is $E_t^\top\widehat q_t+X_t^\top(\widehat q_t-q_t)$ before downstream gates. For a fixed linear logit-gap read $L$, the exact scalar margin test is $m+L(E_C)+\Delta_{\mathrm{direct}}>0$. Combining (U), (T) and the margin test gives a decision rule for specified inputs. No function of just $\eta,\alpha,C,p$ can decide survival without scales, directions and the observation margin.

**Sharp envelope.** The rank-one factor has eigenvalues 1 on $k^\perp$ and $1-\beta\|k\|^2$ along $k$. When $0\le\beta\|k\|^2\le2$, $\|M_t\|_2\le a_t=\max_j\alpha_{tj}$. Check the hatted condition too. For bracket norms at most $f_i$ in Frobenius norm,
$$
 \|E_C\|_F\le\left(\prod_i\hat a_i\right)\|E_0\|_F+
 \sum_i f_i\prod_{j>i}\hat a_j .
$$
Equality is possible for aligned generic defects along a common untouched direction with scalar decay. For constant $a<1,\ f_i=f$ the gain is $G_C(a)=(1-a^C)/(1-a)\le\min(C,(1-a)^{-1})$. The exact worst case for a scalar observation with independently selectable defect balls is the sum of radii times the corresponding backpropagated dual norms, by aligning each defect with its adjoint. A shared weight error need not attain that worst case. An exponential explosion in token count is **not** implied. A log-gate lower bound limits maximum forgetting, and supplies no uniform upper bound below 1 for retention. Endogenous input changes through other layers need their own bounds.

**Scalar survival corollary.** On an invariant scalar channel with transition $\rho_i$ and incremental drive $b_i \eta d$, the ideal endpoint shift is $\eta d\,G$, $G=\sum_i b_i\prod_{j>i}\rho_j$. For a first merge use $[Q(w+\eta d)-w]G$. With only one final state cast and represented baseline $s$, substitute that shift into (U) at $s$ for an iff. For constant positive drive coefficient $b$, $\rho=\alpha(1-\beta k^2)\in[0,1)$, $G=bG_C(\rho)$. A positive sidecar survives strictly above $\eta=h_+(s)/(dG)$ for $dG>0$, with the tie rule at equality. If each pre-store error has known absolute bound $r_i$, final deviation before the last cast is bounded by $\sum_{i<C}r_i\prod_{j>i}|\rho_j|$ for exact other operations. Subtract that budget for a sufficient survival test. Repeated stores can stall forever even when one final store would move.

### B2 · FlashKDA's actual range constraint and a sharper state bound

[FlashKDA v1 design §§1–3](raw_t0/flashkda/repo/docs/20260420-flashkda-v1-deep-dive.md) and [launch line 31](raw_t0/flashkda/repo/csrc/smxx/fwd_launch.cu) fix **$C=16$** versus FLA's 64. The 8×8 blocks are diagonal solve tiles. The [wrapper lines 20–40](raw_t0/flashkda/repo/flash_kda/__init__.py) expects `lower_bound` in $[-5,0]$. The [binding line 128](raw_t0/flashkda/repo/csrc/flash_kda.cpp) scales it by $\log_2 e$. Validate it at dispatch. In ideal natural-log units [K1 lines 304–328, 448–466](raw_t0/flashkda/repo/csrc/smxx/fwd_kernel1.cuh) uses
$g_{ij}=\log\alpha_{ij}=-L\,\sigma(\exp(A_{\log})(g^{raw}_{ij}+dt_j))$
with $L=-\mathrm{lower\_bound}$. It evaluates approximate base-2 exponentials of signed cumulative sums, then casts products with normalized keys or queries to BF16. [K2 lines 716–726, 784–803](raw_t0/flashkda/repo/csrc/smxx/fwd_kernel2.cuh) uses FP32 register carry with FMA, a BF16 matrix-multiply view, and optional BF16 or FP32 final state.

**Range iff.** For unscaled *bare factors* $\exp(\pm\sum_{i\le t}g_{ij})$ to lie within the positive normal interval $[f_{\min},f_{\max}]$ throughout an actual chunk, it is necessary and sufficient that
$$
 H_C=\max_j\sum_{i=1}^C(-g_{ij})\le
 \min\{-\log f_{\min},\log f_{\max}\}.
$$
Monotonicity puts the extremes at the last prefix. The worst case over the gate envelope is $CL$, attainable in the limit. BF16 gives $126\log2=87.3365$, so $L=5$ allows at most 17 whole tokens by this test. At 16, $\exp(\pm80)$ ranges from $1.805\cdot10^{-35}$ to $5.541\cdot10^{34}$. Even one worst-case step fails the E4M3FN **normal** test absent rescaling. The bound covers neither approximate exponent error nor all products. For instance $2^{-20}e^{-80}<2^{-134}$ rounds to BF16 zero. Test nonzero product magnitudes with their scales, actual subnormal/FTZ policy, and a log-domain guard for approximation error. Decreasing $C$ improves this range test but can increase boundary casts. No scalar decay floor certifies mantissa survival.

**Exact chunk decomposition.** Write $D_{:i}=D_i\cdots D_1,\ D=D_{:C}$, use row matrices $A_i=k_i^\top D_{:i},\ B_i'=k_i^\top D_{:i}^{-1},\ R=B'D$, and stack $v_i^\top$ in $V$. For $0<\beta_i\le1,\ \|k_i\|\le1$ define
$$
 T=\operatorname{diag}(\beta_i^{-1})+\operatorname{tril}(A B'^\top,-1),
 \qquad U=T^{-1}(V-A X_0).
$$
An inactive write $\beta_i=0$ can be skipped while retaining its decay. Expanding $X_i=D_i X_{i-1}+k_i u_i^\top$ and $u_i^\top=\beta_i(v_i^\top-k_i^\top D_i X_{i-1})$ gives these triangular equations row by row. Consequently
$$
 X_C=D X_0+R^\top U,\qquad
 P=M_C\cdots M_1=D-R^\top T^{-1}A .
$$
This is the real-arithmetic operator represented by the weighted solve in [the reference, lines 206–241](raw_t0/flashkda/repo/tests/torch_ref.py). Its explicit `INV` inverts the **unit-diagonal** system before right multiplication by $\operatorname{diag}\beta$.

**Uniform weighted solve bound.** Complete the strict lower triangle of $AB'^\top$ symmetrically with diagonal $\|k_i\|^2$ to obtain $G$. It is positive semidefinite. Take independent zero-mean unit-covariance innovations and an independent unit-covariance start, $z_i=D_i z_{i-1}+(I-D_i^2)^{1/2}\varepsilon_i$. Each $z_i$ has identity covariance. The covariance of the scalars $k_i^\top z_i$ is $G$. Hence
$$
 \operatorname{sym} T=
 \operatorname{diag}(1/\beta_i-\|k_i\|^2/2)+G/2\succeq\mu I,\qquad
 \mu=\min_i(1/\beta_i-\|k_i\|^2/2)\ge1/2.
$$
By Cauchy–Schwarz $\|Tx\|\ge\mu\|x\|$, so $\|T^{-1}\|_2\le2$ for **every** $C$. The constant is sharp in the limit of unit gates, unit beta and identical unit keys. The inverse becomes first differences and the alternating-vector gain is $\sqrt{4-3/C}$. This bounds the weighted inverse, not the condition number $\|T\|\|T^{-1}\|$, the unweighted stored inverse or numerical accuracy of an arbitrary implementation.

**Exact split of carry and read errors.** For fixed $D,k,\beta$, let the incoming carry be $\widehat X_0$, its BF16 view $\widehat X_0+e$, and actual solved rows $\widehat U$. Define $r=T\widehat U-[V-A(\widehat X_0+e)]$ and $\xi=\widehat X_C-D\widehat X_0-R^\top\widehat U$. Substitution yields
$$
 \boxed{ E_C=P E_0+(P-D)e+R^\top T^{-1}r+\xi .} \tag{K}
$$
A residual-view cast acts through $P-D$. A rounded stored carry entering the whole recurrence acts through $P$. In particular $\|P-D\|\le2\prod_i a_i$, and for constant scalar $\alpha$ and identical unit keys the norm is exactly $\alpha^C(1-\prod_i(1-\beta_i))$. With no writes the view error has zero state effect. If comparing different keys or gates, split off their real transition changes using (T), or absorb their effects into measured defects with a common reference. Avoid counting the same error twice.

**Sharp energy law for value errors and solve residuals.** Put $Y_0=0,\ Y_C=R^\top T^{-1}r$, $\gamma_i=2/\beta_i-\|k_i\|^2\ge1$. Then
$$
 \boxed{\ \|Y_C\|_F^2\le
   \sum_{i=1}^C \frac{\|r_i\|^2}{\gamma_i}
                     \prod_{j>i}a_j^2\ \le\ \|r\|_F^2 .\ } \tag{E}
$$
Indeed $r_i$ is an additive value perturbation. Let $Z=D_iY_{i-1}$, $u=\beta_i(r_i-Z^\top k_i)$, $Y_i=Z+k_i u^\top$. Expanding gives the identity
$$
 \|Y_i\|_F^2=\|Z\|_F^2+\|r_i\|^2/\gamma_i-
                   \gamma_i\|u-r_i/\gamma_i\|^2 .
$$
Drop the last square and iterate. A unit key, unit beta and only the last row perturbed give equality in the unit bound. For constant $a$, per-row error $\le f$, the bound is $f\sqrt{G_C(a^2)}$, with **no independence assumption**. Generic defects in (T) have a different gain. Conflating the two can sharply overprice value precision.

### B3 · A closed-form budget for a recurrent projection

For a value group on fixed inputs $x_i$ let $E_W=\widehat W-(W+\eta d)$ include actual decoding and merging. With other inputs fixed, take $r_i=E_W x_i$ in (E). Define
$$
 H_v=\sum_i \frac{\prod_{j>i}a_j^2}{\gamma_i}\,x_i x_i^\top,\quad
 b_v=\sqrt{\operatorname{tr}(E_W H_v E_W^\top)} .
$$
Then $b_v$ bounds endpoint state error. With convolution or nonlinearity use actual post-transform value errors or a proved envelope. For one unmerged full-precision adapter plus a decoded base use the base error and separately price activation casts. For BF16/FP8 normal RNE a simpler sufficient choice is
$$
 p\ \ge\ \left\lceil\log_2\!\left(
 \frac{\ell\,\|W+\eta d\|_F\sqrt{\operatorname{tr}H_v}}{\epsilon_{\mathrm{out}}}\right)-1\right\rceil ,
$$
where $\ell$ bounds the downstream map into the observed margin and $\epsilon_{\mathrm{out}}>0$ is allocated slack. This follows from $b_v\le\|E_W\|_F\sqrt{\operatorname{tr}H_v}$ and $u_p=2^{-p-1}$. Take zero contribution separately. It controls *absolute error*. To retain a fraction $1-\delta$ of a nonzero signed ideal adapter shift, set slack to $\delta|\Delta_{\mathrm{ideal}}|$ for $0<\delta<1$ and include the reference-path error if the baseline is approximate. If both ideal and deployed shifts vanish, no directional survival claim follows.

**Exact reusable score for a tied value projection.** The same weight error acts on every token. Suppose only $v_i=W x_i$ changes, with $x,k,\alpha,\beta,q$ fixed and exact other arithmetic. Instead of forming the covariance, carry one small matrix per active input group
$$
 L_0=0,\qquad L_i=D_iL_{i-1}+\beta_i k_i(x_i^\top-k_i^\top D_i L_{i-1}).
$$
Then the exact error is $E_C=L_C E_W^\top$, and the exact read error is $E_W L_C^\top q_C$. Substituting into (T) proves this by induction. In particular $L_C^\top L_C\preceq H_v$ by applying (E) to every one-row $E_W$. For an unknown weight error of Frobenius norm at most $r$, the worst read norm is **exactly** $r\|L_C^\top q_C\|$, attained by a rank-one error with right vector parallel to $L_C^\top q_C$ when nonzero. For a downstream linear gap $c^\top o_C$ the worst shift is this quantity times $\|c\|$. With a known update and a realized merge, evaluate the signed shift directly. This preserves cancellations and the direction of the write. It requires no full parameter Jacobian.

[`value_transfer`](astra_lpi506.py#L385) implements the recurrence with $O(C d_k g)$ operations and $O(d_k g)$ state for group size $g$, reusable across candidate formats. Nonlinear transformations upstream of the write break the exact factorization unless they preserve that linear dependence. In those cases return to post-transform defects in (E).

**Keys, gates, queries and output gates.** For any other writer use (T) with $f_i\le\|\Delta M_i\|_2\|X_{i-1}\|_F+\|\Delta B_i\|_F+\|\xi_i\|_F$. Calculate the small matrix differences directly or bound the key term by $\|\hat k\hat k^\top-kk^\top\|_2\le(\|\hat k\|+\|k\|)\|\Delta k\|$. Carry query and output-gate errors separately through the output equation. In [Qwen3.5 lines 556–588 and 657–667](https://github.com/huggingface/transformers/blob/main/src/transformers/models/qwen3_5/modeling_qwen3_5.py#L556-L667), `a` controls decay, `b` controls beta, `k,v` write, `q` reads, and `z` gates the normalized output **after** state update. A fused `in_proj_qkv` spans both roles. A high `z` sensitivity can propagate into subsequent layers without a direct same-layer state write.

## EMPIRICAL_TOY_VERIFIED

Run from this directory. The second command uses the available CPU PyTorch environment and checks the cached source directly. The first needs Python 3.10+, NumPy and the local ftlc text files. Both print JSON and fail on an invariant violation.

```bash
OPENBLAS_NUM_THREADS=1 uv run --no-project --with numpy python -B astra_lpi506.py
CUDA_VISIBLE_DEVICES='' OPENBLAS_NUM_THREADS=1 ~/.venvs/aletheia-gpu/bin/python -B astra_lpi506.py --reference
```

[Receipt](astra_lpi506_receipt.json) uses NumPy 2.5.5, PyTorch 2.15.0 and Transformers 5.24.0. The standalone run also passed with NumPy 2.6.0. Each run reproduced its own output byte for byte on repetition. Exact fractions cover the homogeneous identity, loop loss cube and scalar state witness. SVD, log losses, Gaussian samples, triangular solves and the reference comparison are numerical checks, with tolerances in [the script](astra_lpi506.py). No bitwise CUDA or checkpoint replication is claimed.

### Controlled loops and cache

* `path_checks` gives Eq. 13 residual **0** in rational arithmetic, coefficient sum $7/3$. The normalized counterexample gives $G_{10}=G_{01}=0.3679411,\ G_{11}=0.5968638$. Masking the residual before softmax passes a swap test. Leaving a masked residual in the denominator fails it.
* `reference_checks` runs the cached `_Read` on five synthetic sources and compares with RMSNorm depth attention plus an explicit key bias. Maximum absolute discrepancy **$3.58\cdot10^{-7}$**. With the position query zero the content-only version agrees. Backpropagating `build_cache` → `opd_loss` through a fixed random head at uniform initialization gives position/content gradient norms **0.34393 / 0.54265**.
* `opd_checks` uses two identical block outputs $B_s=w+B_{s-1}/2,\ B_0=h=0$. The uniform five-source exit is $u=1.3w$. Sixteen distractor logits $0,-.01,\dots,-.15$ compete with $-3+u,-3-u$. The anchors share the distractors and swap $(-6,6)$. Initially every selected reward is zero, $q=b$, and the exact OPD gradient vanishes. The 200-step numerical run leaves $|w|<10^{-30}$. Three CE steps of size 0.59 admit the correct token to top 16 while it still loses top 1. The new OPD gradient is −0.94144 and 200 fixed-cache steps of size 0.1 make it win. A fourth CE-only step also wins. This isolates a support mechanism, with no claim of OPD necessity or SFT uniqueness.

For `loop_cube`, use $h=1$, duplicate $B_s=a+bB_{s-1}$ in each pair of slots, $B_0=0$. Read $r_1=(1+2B_1)/3,\ r_3=(1+2B_2+2B_3)/5$. Use squared loss $(r_3-5/2)^2$ as a scalar proxy, distinct from the true log objective above. Enumerate all eight tied-update masks, covering all six orders. Start at $(1,1/2)$ and propose $(1/4,1/4)$. Protect the first coordinate. For the curved control start at $(1,0)$ and add $b^2$ to $B_1$ only. The initial Pass‑1 Jacobian is still $(1,0)$.

| Displacement | Pass‑1 exit | Final exit | Total decrease $I$ | $\lambda_{\min}$ |
|---|---|---|---|---|
| Full | $1\to7/6$ | $3/2\to357/160$ | $23751/25600$ | $2227/2639$ |
| Projected, affine Pass 1 | $1\to1$ | $3/2\to73/40$ | $871/1600$ | $1$ |
| Projected, curved Pass 1 | $1\to25/24$ | $1\to789/640$ | $263879/409600$ | $255744/263879$ |

The curved case flips a logit decision at $49/48$. The affine projection increases attribution to 100% **while reducing total gain**. `projection_checks` also verifies the 101× refit variance ratio, a lost target direction, a redundant constraint and the 200-step spectral prediction $.99^{400}=0.01795055$ for squared residual in the slow scalar mode.

### Precision, allocation and decision probes

`merge_checks` draws 500,000 iid standard Gaussian weights, rounds the base to BF16, draws an independent Gaussian direction and rescales its norm exactly up to floating arithmetic. Seed 506. The cosine is between intended and realized **updates**.

| Relative update norm | N4 Probe B reported erasure | Independent erasure | Independent cosine |
|---|---:|---:|---:|
| $10^{-3}$ | 78.1% | 77.6052% | 0.63167 |
| $5\cdot10^{-4}$ | 88.8% | 88.3756% | 0.46258 |
| $10^{-4}$ | 97.9% | 97.6646% | 0.20728 |

The [N4 map, line 36](DISCOVERY_MAP_N4_INFER_SYSTEMS.md) supplies the first column of observations. There is no basis for treating the difference as sampling noise from a known identical experiment. On **one fixed** $w=(1,2^{-12},\ldots,2^{-12})$ of length 100, both $\Delta_1=.001w$ and a matched-norm $\Delta_2$ with its last 99 entries $10^{-4}$ have no zero entries. They erase **100% and 1%** respectively. More importantly, $w=(1,4)$, $d=(.005,-.005)$, $X_1=(1,1)^\top$ give $dX_1=0$ but $[Q(w+d)-w]X_1=1/128$. **Projection and storage do not commute.**

`chunk_checks` ran 150 seeded scalar- and channel-decay cases at chunk lengths 1, 2, 5, 16 and 32, comparing serial against real chunk math in float64. Maximum Frobenius difference $1.05\cdot10^{-15}$ or less. It injects BF16 view and solved-row rounding, checks (K) and (E), and reaches a defect-to-bound ratio of 0.999999995. These are algebra tests including off-design lengths, without FlashKDA GPU execution.

`transfer_checks` compares the shared-weight formula with two separate state replays for 128-input groups over 1, 4, 16 and 64 tokens. Actual errors used 49.38%, 74.66%, 60.60% and 52.44% of the respective energy bounds. The test also constructs a worst-direction perturbation.

`allocation_check` uses two identical 128-weight groups, active coefficient .054 and scale-setting coefficient 1. Compare nearest-grid W4 ($s=1/7$, one 16-bit scale), unscaled E4M3FN and BF16. One group writes a scalar value for 16 steps with $k=.25,\beta=1,\alpha=.999$, the other contributes once to the logit. The exact value gain is 2.559923. At total absolute error budget .056 the minimum is **E4M3 for the writer and W4 for the read**, 1,552 bits and bound .055760. W4 alone on the writer costs .138236 error. This example prices storage only and uses plain grids. It makes no GPTQ throughput prediction.

## DISPUTE_RESOLVED

### What §5.1 and Appendix A establish

**Conversion is already impaired.** [ReDAPT Table 3](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=7) reports mean competition-math accuracy. At 8B the looped scores *before → after OPD* at 0, 3k, 6k and 12k SFT steps are **0.00 → 1.46**, 58.65 → 62.01, 63.37 → 72.33 and 72.99 → 80.00%. At 4B, OPD-only gives 0.07%, SFT 67.22%, SFT+OPD 73.96%. The nonrecurrent OPD-only controls give 67.47% / 69.72%. The table does not show OPD destroying a healthy 8B loop or random token generation. Nor does it test OPD→SFT.

At 4B after OPD alone, truncating at 1/2/3 visits gives 36.49/7.92/0.07%. After SFT it gives 0.17/3.75/67.22%. This supports a changed dependence on recurrence.

The [App. A.1 oracle](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=15) compares windows, including a common $h,B_2$ exit. A Bayesian mixture with one prior per window has probability $\sum_e\pi_e P_e(w)\le\max_e P_e(w)$ by telescoping the posterior predictive probabilities. Therefore $\Gamma=\mathbb E[\min_e L_e-L_3]>0$ is exactly an average win over the hindsight oracle and sufficient against that mixture class. It says nothing universal about token-switching selectors. At 8B the cost/gain of dropping $B_1$/adding $B_3$ at conversion is .817/.145 nats per token, with $\Gamma=-.757$. After OPD only $\Gamma=-.189$, after 12k SFT $+.025$, after both $+.035$. The 4B −.457 is the **OPD-only oracle gap**, not a removal cost. [App. D.2 lines 4341–4378](raw_t0/triad/arxiv_2612.44397v1.txt) gives a direct counterexample to an activation threshold. Successful 4B has $A_3/A_1=.999$, above unity on only 36/91 problems.

**Different interventions.** [Table 7](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=8) and [G.1](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=25) compare each checkpoint's own reader, coda and head over 104,832 fixed Skywork positions, averaging within problems and then over 91 problems. Where anchors agree, Pass‑1 agreement goes 84.23→81.02 and 78.14→75.76, **−3.21 and −2.38 percentage points**. Where they disagree it rises by 4.93 and 4.89 points. A blanket freeze could remove useful gains. [Table 9](raw_t0/n4/p5_arxiv44397/2612.44397v1.pdf#page=17) instead uses 64 trajectories per scale from the first training cache with non-core weights already at step 200. The 89.19% / 90.47% minima concern the remaining core-only decrease, itself 48.0% / 48.5% of total decrease in that order. The paper explicitly caps the local theorem's bound at 53.3% / 48.3% for this displacement. None of those fractions identifies the source of the agreement regression.

### Ajax, FlashKDA and the serving swing

[Ajax stages 6–8, lines 143–204](raw_t0/pewdiepie/ajax_stages.js) describe a merged SFT adapter followed by an **unmerged** GRPO adapter. GRPO learning rates were $10^{-5},2\cdot10^{-5}$. The site gives no 78.1% measurement. The W4A16 symmetric GPTQ g128 build kept 74 reported exclusions, seven standard entries including the small gates and 67 swept modules including all **48 combined** `in_proj_qkv`/`in_proj_z` modules and linear layers in 0, 1, 30, 31. It quantized 133 modules. Treat category counts as reported and deduplicate actual module names.

Calibration used 256 source trajectories of 4,096–17,835 tokens, mean 6,048, with **`--max-seq-len 8192`**. Full 17,835-token calibration passes are unestablished. Short rows reportedly lost 6.8 GAIA points, pure g128/g64 lost 4.4/7.8. The mixed result was 52.2 versus 54.7, −2.5 ±4.3 points. Proxy KL .0128 and 98.5% top-1 agreement did not settle end-task quality. This is a useful starting allocation, with no universal 74-module necessity theorem. The row-norm KL ablation likewise cannot identify a depth law without assumptions on activations, alignment and layer dependence.

**A mechanism that suffices.** [Ajax stage 1, lines 9–23](raw_t0/pewdiepie/ajax_stages.js) reports 0.20 and 0.50 across ten agent tasks on byte-identical requests. At a shared prefix let the old winning logit be $l_w$ and drift be $\Delta l$. A strict reversal occurs iff some competitor has $\Delta l_j-\Delta l_w>l_w-l_j$. Thus a gap $>2\|\Delta l\|_\infty$ protects greedy decoding, sharp by opposite signed perturbations. For sampling with the same uniform draw and vocabulary order, a changed CDF boundary can move the draw to another token. Top-p truncation, speculative acceptance and tool parsing add further discontinuities. After the first divergence both continuations need no longer share the forcing in (T).

`serving_checks` starts at $s_0=1$, $k=1,\alpha=1023/1024,\beta=1/16,\rho=\alpha(1-\beta)$, and uses
$s_i=\rho s_{i-1}+1-\rho+1/1024$.
Per-token BF16 stores fix $s=1$ forever. One endpoint store after 16 exact steps rounds $1.010001139$ to $1.0078125$. Three deliberately placed margins at 1.002, 1.004, 1.006 change ten binary outcomes from 2 to 5 wins. This is an existence proof using a **contractive** GDN channel. Those schedules were constructed, not observed on the two releases.

**What is unresolved.** [vLLM 0.19.0 dispatch](https://github.com/vllm-project/vllm/blob/v0.19.0/vllm/model_executor/layers/mamba/gdn_linear_attn.py#L111-L142) already supports backend selection. The [0.19 Triton path](https://github.com/vllm-project/vllm/blob/v0.19.0/vllm/model_executor/layers/fla/ops/chunk_delta_h.py#L81-L185) and [0.22 path](https://github.com/vllm-project/vllm/blob/v0.22.0/vllm/model_executor/layers/fla/ops/chunk_delta_h.py#L82-L210) both carry FP32 registers and cast for dot products. The latter also has 64-bit index arithmetic at the tail and an optional exp2 branch. Source differences do not reveal the executed path. Only the later recipe lists Triton GDN prefill, Triton attention, sampler override, MTP, prefix caching and parser settings. A 262,144-token limit gives no actual trajectory lengths. [Odysseus routing lines 30–64](raw_t0/n4/p2_pewdiepie/odysseus_src/route_tools.py) can also change the offered tool set.

Conditional on binary paired outcomes on the same ten tasks, let $j=0,1,2$ be joint wins. Gains/losses are $5-j,2-j$. Under independent exchangeable discordant signs the exact two-sided probabilities are $2\sum_{i=0}^{2-j}\binom{7-2j}i/2^{7-2j}$, namely .453125, .375, .25. None of the possible pairings rejects that null at the 5% level. If scores are fractional these calculations do not apply. Neither the direction of numerical bias nor a kernel cause is identifiable from the aggregate.

### ftlc · Three transferable compiler invariants

The [N4 samples](raw_t0/n4/p3_ftlc/src_samples) match the relevant ftlc snapshot `a7bc9d71f1ce`. [all.cpp lines 4–56](raw_t0/ftlc/repo/src/cuda/ptx/all.cpp) is a unity compilation unit. Its 53 includes comprise two IR files, **35 pre-emission PTX files** including analyses, calls and the scheduler itself, and **16 emission files**. The file count cannot measure passes executed or transformations fired. [device.cpp lines 348, 391–427](raw_t0/ftlc/repo/src/cuda/ptx/device.cpp) schedules conditional and repeated work. [Emitter lines 8–25](raw_t0/ftlc/repo/src/cuda/ptx/emit/emitter.cpp) calls HalfRegisters after coalescing. [Device generation lines 140–150](raw_t0/ftlc/repo/src/cuda/driver/device_pass.cpp) and [runtime lines 407, 544](raw_t0/ftlc/repo/src/cuda/rt/runtime.cpp) show custom PTX generation plus driver compilation. The backend is independent of LLVM code generation. The [project license note](raw_t0/ftlc/repo/readme.md) acknowledges some LLVM-derived math routines.

M2 §11 retracts §3's identical-PTX premise. Two remaining corrections matter. The source tests **comparable dominance** and **either** quiet direction. It does not require mutual dominance or both sides quiet. A small speed difference reveals nothing about pass firing. N4's expectation of lower physical register pressure is also unverified.

1. **Preserve every inter-thread ordering edge.** [IdleBarriers lines 11–69](raw_t0/n4/p3_ftlc/src_samples/idle_barriers.cpp) recognizes a specific full-block barrier, rejects unresolved or other barrier-like calls, compares dominators, skips loop sites and searches predecessors or successors through quiet operations. For a portable sufficient rule, certify two consecutive unconditional full-CTA rendezvous with identical participants, matching scope and barrier protocol, first dominating second and second postdominating first. Exclude side exits, reentry, alias escape, volatile, traps, clocks, other collectives and pending asynchronous work. Require terminating, deterministic thread-private intervening code. Delete **one**, recompute and recheck.

   The proof follows by commuting private work across the remaining rendezvous. Every visible before/after pair retains its happens-before edge. Deleting both on the same old analysis admits a stale peer read in `shared write → A → private → B → peer read`. The executable two-lane phase model checks all four keep sets. For the actual barrier contract see [NVIDIA PTX ISA, parallel synchronization](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-bar).
2. **Prove low-half observational equivalence on a whole def-use class.** [HalfRegisters lines 14–31, 50–84, 115–165](raw_t0/n4/p3_ftlc/src_samples/half_registers.cpp) propagates wanted and disallowed flags through union-find. Let $\pi(x)=x\bmod 2^{16}$. Every transformed operation must satisfy $\pi f=f_{16}\pi$ on its data inputs and every observation must factor through $\pi$. Hold predicates, addresses, memory width, ABI, initialization and live aliases fixed. Induction on dynamic instructions proves equality for permitted moves, selected low halves and selects with identical predicates. A right shift by 16 distinguishes 0 from 65536. Extract high bits from the full source first. Reject unknown uses, full comparisons, high-half consumers and wide carries. The script checks select and high-bit counterexamples on 65,536 pairs. Use typed IR.

   In the text implementation `look` strips a predicate before pattern recognition while `with_halves` tests extraction forms from the original operation start. A predicated masked extraction deserves a parser regression test. Reachability as a generated miscompile is unconfirmed.
3. **Prove address and accumulator ranges independently.** [IntRanges lines 421–457](raw_t0/ftlc/repo/src/cuda/ptx/analysis/ranges.cpp) can replace an overflowing abstract 32-bit block-index product range by $[0,2^{31}-1-2^{20}]$, then mark no signed wrap. [mark_exact lines 146–152](raw_t0/ftlc/repo/src/cuda/ptx/addresses/offsets.cpp) calls that analysis. For `grid.x=2^21, block.x=1024` the last block base is **2,147,482,624**, exceeding the asserted ceiling **2,146,435,071** while still positive signed i32. Adding 1,024 reaches $2^{31}$ despite the inferred headroom. This falsifies the range fact when applied, even at exactly $2^{31}$ threads. No binary was run.

   Widen operands **before** multiplication, check the widened product, offsets, byte strides, halos, packed tails and allocation bounds. Separately require $|s_0|+\sum_i |a_i b_i|\le2^{31}-1$ for an order-independent signed-i32 certificate. With four unrestricted signed INT8 products per reduction index and zero start the worst positive sum is $4K\cdot128^2$, so $K_{\max}=32767$ is sharp for that model. The next all-$(-128)(-128)$ case reaches $2^{31}$. Recompute from the actual packing and reductions. Intentional modular truncation needs its own output semantics.

**What the speed table proves.** Recomputing the [12 printed ratios, lines 7–20](raw_t0/ftlc/repo/docs/cuda-benchmarks.md) gives geometric means **27.2753× clean build, 1.07441× speed**, speed **1.03739×** without Quicksilver. The “short form” note belongs to CloverLeaf. Some custom launchers are disclosed without row-specific attribution. Driver JIT is deferred to first start, so the build result cannot stand in for time to first correct answer. Neither all-noise nor pass-driven speedup follows without repetitions and toggles. The [experimental warning, lines 10–13, 53–57](raw_t0/ftlc/repo/docs/cuda.md) explicitly covers silent wrong results and the large-grid signed-product limit.

If the only difference were a fixed time saving per prompt, then $n(1/r_{\mathrm{nv}}-1/r_{\mathrm{ftlc}})$ would be independent of length. The [512/2048-token rows](raw_t0/ftlc/repo/docs/cuda-benchmarks.md) imply **81.05/38.97 ms** on B300 and **66.38/82.45 ms** on B200. The simple model fails at the printed rates. Variable launch count, code generation and noise remain plausible. DeepSeek decode is .99× on both. Kimi K3.1 MXFP4 prefill is .95/.97×. These observations establish neither a bandwidth ceiling nor kernel equivalence.

## ACTIONABLE_UPGRADE

### [weft-loom #104](https://github.com/Moissanite-Labs/weft-loom/issues/104) · Make residual access testable

1. Match the issue's token and recurrent-token controls, conceptual-only B, output-only residual C, budgeted access D, interacting streams E and continuous non-graph F. Hold representation, information and training budget fixed before varying loop count. In B/C forbid **all** residual influence on the reasoning path, including normalization mass, queries, selection, sequence lengths, caches and dynamic computation. With conceptual state fixed, swap the residual and assert identical pre-decoder traces and decisions. In D require the same property for unread spans and charge every access. In E compare fixed fusion, content-only, explicit source bias and shuffled residual controls. Log both stream masses.
2. At conversion and after each SFT checkpoint, measure final/early margins, top-16 inclusion of demonstration tokens, centered reward energy, $\Gamma$, and (A) before and after projection on a matched prefix panel. Cross fixed demonstrations versus own rollouts and frozen versus refreshed support. A disappearing gap when support is matched supports a coverage explanation. A large inaccessible component after normalization correction implicates insufficient local directions. A large slow term alone suggests changing conditioning or budget. A small predicted error with poor replay rejects the local approximation. Use matrix-free Jacobian and transpose products, report rank tolerances and residuals.
3. Compare unconstrained OPD, projected **optimizer displacement** including moments and decay, and a frozen-first-visit sidecar. Recompute $A d_{\mathrm{realized}}$ after decoding, all four edges, total $I$, both terms of Eq. 14, and Agree/Disagree changes with the exit stack frozen and then changed independently. Restore only the first visit while holding all else fixed to isolate that causal contrast. Reject a claimed exact fix on any protected top-1 regression. Report lost beneficial changes too. Quantify parameter and output variance separately.
4. Use paired multilingual worlds, withheld structures, semantic minimal pairs and exact-quotation controls per the issue, with at least five paired seeds for learned comparisons. Charge encoding, residual retention, lookup, all visits and decoding. Promote only on the held-out quality/cost frontier without losing scope distinctions. No claim of language independence follows from low loss or projection alone.

### silic0n · A finite allocator with an explicit reject condition

Start with the Ajax exclusions as a comparison arm. For each module/group and candidate format, measure the decoded error including the unmerged path, saturations, actual state dtype, and costs in bits, reads and latency. Tag **write, transition, read, output gate** separately. For each protected observation $s$, build a nonnegative logit-gap error bound $b_{smf}$ for group $m$, format $f$, from (E), (T) or a certified downstream gain. Record range validity from `factor_range` plus product checks. For an additive cost model solve
$$
 \min_{f_m}\sum_m c_{mf_m}
 \quad\text{subject to}\quad
 \sum_m b_{smf_m}+b_{s,\mathrm{arithmetic}}\le \epsilon_s
 \quad\text{for every }s,\qquad \mathrm{rangeOK}_{mf_m}.
$$
Choose $\epsilon_s$ strictly below the observed positive gap, or below half the gap for a per-logit infinity bound. [`allocate`](astra_lpi506.py#L353) exhaustively checks small instances with exact sums of supplied binary64 bounds. Use a multiple-choice integer program for many groups. Return **infeasible** if no format qualifies. Tighten precision, split/rescale chunks, or retain the sidecar and rerun. Uniform bounds over the intervening configurations justify summing by telescoping. Isolated ablations alone are heuristic. Use outward bounds or high-precision log-domain suffix products for long traces. The CPU implementation is a reference, not an interval arithmetic engine.

In dual streams propagate the error of each numerator and denominator. If $N=Zr,\ |\Delta Z|<Z$, then
$$
 \|\Delta r\|\le(\|\Delta N\|+\|r\||\Delta Z|)/(Z-|\Delta Z|).
$$
This follows by subtracting the two quotients. It prices a gate error even on a small residual vector. Include the effect of the actual source masks and avoid charging a nonexistent state writer. Evaluate long raw trajectories, record effective calibration truncation, and use disjoint paired end tasks. [Kimi K2.5 v3 lines 563–570, 737–738 and 2110–2114](raw_t0/arxiv/2602.02276v3.txt) separately document train/inference mismatch handling, a BrowseComp context-policy swing of 60.6→74.9 and selective FP8 activation compression. These justify controls. The K2.5 PDF is not the specification of either AttnRes or FlashKDA.

### [kernels #128](https://github.com/Moissanite-Labs/kernels/issues/128) · Require a complete exact result

Apply the three compiler checks above to the issue's complete algebraic pipeline. Retain independent exact signed/cancellation/boundary oracles through encode, pack, multiply, reduce, reconstruct and decode. Report cold build, fresh-cache driver load/JIT, first correct result and warm reusable-packing runs separately. Compare $T_{\mathrm{build}}+T_{\mathrm{cold}}+nT_{\mathrm{warm}}$ on like workloads with the same mathematical output. Toggle passes individually and jointly, record firings and PTX/SASS changes, allocated registers, spills, barriers, launches, transfer bytes, memory, power/clock conditions and paired spread. Compare the strongest exact baselines and ordinary real negative control. Lower operation counts or a faster approximate neural kernel cannot satisfy a bit-exact comparison.

### Serving attribution · A falsifiable replay

Freeze checkpoint and adapter hashes, tokenizer/template, serialized tokens, policies, tool schemas/results and parser, scheduler/batch layout, RNG draws, driver, hardware and state/cache dtypes. Run teacher-forced prefixes with speculation and prefix reuse off, first in the same backend across releases, then change only GDN backend where supported. Record unsupported cells. Compare against a high-precision serial reference at prefill boundaries, partial chunks and the first decode. Capture normalized keys, gates, FP32 carry, matrix-multiply views, triangular residuals, logits and winning gaps.

Locate the **first** difference. Substitute the reference state and replay. If the margin flip survives the state replacement, the state-only explanation fails for that event. If teacher-forced logits coincide, isolate sampler uniforms, MTP acceptance, cache reuse and tool handling individually. Finish with free-running paired seeds, discordant counts and uncertainty. Include base/changed harness × base/changed weights × pinned stack. Do not compare ten-task percentage points directly to GAIA training gains.

### Audit anchors

The N4 and M2 ReDAPT HTML snapshots share SHA-256 prefix `59144577c5bc`, model `3cbef8bbd5a6`, distillation `7c7bd486d2ed`. [Kimi v3 PDF](raw_t0/arxiv/2602.02276v3.pdf) matches N4 at `20673e307e33`. The [Ajax site cache](raw_t0/n4/p2_pewdiepie/how-ajax-was-made.html) contains the recipe extracted in M2. Local Git snapshots are FlashKDA `b8a96a6db49e`, Odysseus `ff7be8b206da` and ftlc `a7bc9d71f1ce`. All implementation suggestions above are Phase‑1 test contracts. No downstream repository, production model or serving configuration was changed.

## Executive receipt

1. LoopRes is masked depth softmax with source bias. Content-only AttnRes matches under the centered-score test.
2. The 8B conversion already scored 0.00%. OPD alone reached 1.46%. SFT+OPD reached 80.00%.
3. Eq. A decides frozen tangent fitting. Aggregate accuracies cannot identify a unique spectral cause.
4. Exact Pass‑1 execution preservation zeros all four edges. Tangent projection can flip a winner.
5. Same fitted outputs can cost 101× parameter variance. Positive path alignment can still give negative interaction.
6. BF16 erasure depends on cells. The independent $10^{-3}$ probe erased 77.6052%. A cast broke an exact null constraint.
7. FlashKDA uses 16 tokens, FP32 carry and BF16 views. Eq. E bounds value and solve error with sharp unit gain.
8. Price recurrent roles separately. Ajax's 74 exclusions are a starting control.
9. ftlc has custom PTX and deferred JIT. The range assumption fails at $2^{31}$ threads.
10. CPU checks passed. One ULP flipped three toy decisions. Ajax's ten tasks do not isolate a Triton cause.
