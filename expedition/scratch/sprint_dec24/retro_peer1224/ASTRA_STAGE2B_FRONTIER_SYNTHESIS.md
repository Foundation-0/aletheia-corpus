# LPI-345 · Stage 2B frontier synthesis

**Decision for the next run** — Repair activation scaling before comparing quantized causal models. On an initialized CrystalSpinor-1 L6, the archived CPU precision path lets a suffix change earlier logits. This is reproducible with no training. A per-example, per-token scale removes every observed change on the matched fixture. The trained-score impact is unknown.

The next architectural test is a two-sided fast-weight update. It is the nearest contraction that installs a unit key/value binding exactly. Its cost is unusually concrete. On eight orthogonal keys carrying independent uniform labels from a 16-symbol orthogonal alphabet, hard overwrites retain only **80.66%** of exact bindings in expectation. The L6 generator allows exactly these label collisions. Include the amplitude-scaled one-sided control.

For CrystalSpec, use tension to schedule proposals. A decision certificate needs target-relative information. A correct token alone cannot certify the next cache. For the edge model, retain separate axial and diagonal paths as a control. An eight-step *linear* 4:1 stencil cannot recover even the axial operator on either board.

**Evidence policy** — CPU only, CUDA hidden, no Lean builds, no upstream edits. Algebra below is deductive under the stated hypotheses. The independent oracle checks finite witnesses, boundaries, matched controls and deliberate failures. The live test uses the original CPU functions and new initialized weights. Prior runs and screenshots remain attributed. Standard results are background. New combinations are local research candidates, with **zero N2 claims** and no global priority claim.

## 1 · Chain of evidence and the questions it can answer

Paths are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Use `S = scratch/sprint_dec24/`, `R = S/retro_peer1224/`, `C = S/crystalspinor_v0/`, `Z = S/peer_lpi341_excavation/raw/`. The abbreviations below resolve every short line reference in the report.

| Short reference | Direct source | What was used |
|---|---|---|
| F | [R/RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md](RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md) | 5, 25–33 provenance and seven image hashes. 44–60, 85–90, 103–111, 125–126, 138–156, 180–205, 228–243 are the transcriptions. 298–336 contains proposed transfers. |
| D, I | [R/PEER1224_RETRO_CORPUS_DIFF.md](PEER1224_RETRO_CORPUS_DIFF.md) and [R/PEER1224_MECHANISMS_INVENTORY.json](PEER1224_MECHANISMS_INVENTORY.json) | D:18–64, 74–147, 149–177, 183–192. All 74 JSON records cross-checked by ID and category. Counted 10 built, 25 partial, 39 unextracted/dropped. The tags track prior coverage. They confer no independent verification of a peer claim. |
| P | [scratch/portals/ml_wave_dec20/txt_2610.39302.txt](../../portals/ml_wave_dec20/txt_2610.39302.txt) | 115–153, 178–195, 240–245, 353–356, 418–430, 941–990, 1042–1074. Use 955–958 for the spectral statement damaged at 126. |
| ZP, EX | [Z/zenodo_pdf.txt](../peer_lpi341_excavation/raw/zenodo_pdf.txt) and [S/PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md](../PEER_LPI341_ZENODO_ARXIV_EXCAVATION.md) | ZP:1102–1123, 2616–2627, 2672–2686, 3195–3204, 3222–3228, 4298–4305. EX:9–33, 46–57, 96–157, 177–188. |
| L, V, B, J | [C/crystalspinor_l6_split.py](../crystalspinor_v0/crystalspinor_l6_split.py), [C/crystalspinor_model_v2.py](../crystalspinor_v0/crystalspinor_model_v2.py), [C/crystalspinor_model_v2b.py](../crystalspinor_v0/crystalspinor_model_v2b.py), [C/run_stage2b_rtx3080.py](../crystalspinor_v0/run_stage2b_rtx3080.py) | L:28–56,65–138. V:33–120,285–334,477–519. B:88–144. J:80–130,183–193,330–393,418–478. |
| LR, LP | [C/CRYSTALSPINOR_L6_SPLIT_REPORT.md](../crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md) and [C/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md](../crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md) | LR:15–33,57–61,75–93,106–115. LP:5–15,20–28. The peel is inside C. S/CRYSTALSPINOR_WEFT_PR_RECEIPT.md:3–10 identifies #549 and its CPU tests. |
| GDP, DE, DB | [Z/dory_public_gdp.py](../peer_lpi341_excavation/raw/dory_public_gdp.py), [S/dory2_e2e_crystalspec/dory2_crystalspec_engine.py](../dory2_e2e_crystalspec/dory2_crystalspec_engine.py), [S/dory2_stage1b_run/STAGE1B_E2E_BENCH.json](../dory2_stage1b_run/STAGE1B_E2E_BENCH.json) | GDP:177–184,247–257,295–308,387–403. DE:414–422,734–764,1292–1354,1389–1401,1458–1464,1491–1505. DB:92–99,199–204,245–254,327–328,755–784. |
| SQ | `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`, `git show da591ea:sleep_paper/PAPER_DRAFT.md` | Pinned object `da591ea51b9a704089ab5f5ecc2cf83cf537fa64`, lines 54–89,510–550. Separate from checkout HEAD. |
| O | [R/verify_peer1224_astra_stage2b.py](verify_peer1224_astra_stage2b.py) | Function and line references below. [Standalone stdout](verify_peer1224_astra_stage2b.out) and optional live replay in section 8. |

### What the images actually constrain

| Observation | Identifiable quantity | Inference that fails |
|---|---|---|
| F:44–53 WikiText-2, V=256, three seeds, reported 240.00 ± 0.03 TFLOPs | M1 → M1-Muon, 22.94 → 47.98 outlier statistic and +.0148 → +.0304 W8A8. M3 vs M3-AdamW both 2.62, but +.0053 vs +.0044, drift +.0008 vs +.0028. M2 has 24.94 and **+.0043**, below both M3 losses. | 47.98 → 2.62 crosses architectures. The unqualified M3 row does not name its optimizer. A causal Muon interaction, losslessness, the metric definition and equality to full precision are unidentified. D:18 reports +.004. Preserve both sources. |
| Same table and F:55–60 | M3 loses .275 bpb at 1× to M1-Muon and wins .471 at 4× against its NTK column. M3 λ = −.159, a separate K=6→8 RK-B line gives −.183 and 88.2% recovery. In mod-5 the joint bounded/symplectic row gains .75 pp OOD and 5.0 pp depth-10 over overdamped. | Different tasks, metrics, baselines and budgets. No individual integrator effect. Q15 label and approximate storage do not specify every accumulator. Linear-probe R²=.316 lacks probe data and denominator. |
| F:140–156 TinyStories, 20,000 steps, 81.92M tokens | 3.59→3.13M total, 1.62→1.16M core, 24.76→18.79M FLOPs/token. Approx. −12.8% and −24.1%. At T=512, 243→194 ms, 3.61→2.16 GB, about 1.253× throughput at equal work and 40.2% less reported memory. At 128 it is **slower and larger**, 114→135 ms, 1.70→2.13 GB. | A reordering of identical factors cannot remove trainable weights. Rounded 1.97M shell differences do not identify modules. Two lengths do not certify a scaling law. 4,096 tokens/step does not determine microbatching. |
| Same table | **Both** printed validation drifts equal −.033. Both architecture gaps equal −.007. The displayed difference of differences is zero. K=6/8/12/16 PPL is 9.53/9.97/14.33/25.49 vs 9.40/9.59/11.73/17.02. Residual .0224→.0115 and W8A8 +.0002→+.0004 move in opposite directions at the same 1.732×. | Neither a unique long-context mechanism nor a fixed-point certificate follows. Score identical suffix bytes with matched histories and randomize only the extra context. |
| F:180–205 | 12,000 6×6 positions, reported Zig depth-3 minimax, seeds 42–44. Static 8×8 45.0 vs 45.9, against Oracle(d1) 77.5 vs 63.3, against ConvResNet 57.8 policy and 80.0 value. | The 14.2 pp and 22.2 pp contrasts change different things. D:18,86 puts Edax and SVD→C++20/NEON in a future tip. No evidence that this produced those results. |
| F:235–243 | Five column specifications, a literal visual row isometry, an intervention score and a transpose. Col 4 names BTSP. | No BTSP weight equation or causal intervention distribution is specified there. F:318–319 proposes an implementation. No runtime, hazard, rollout or transfer win has been demonstrated here. |

**Prior boundary.** EX:96–157 already contains GDP, complex WY, pulses and generic error propagation. S/peer_pingpong/ROUND2_ASTRA_ULTRA.md:179–191,222–254,256–270 covers stencil isotropy, orientation, Schur SNR and a logit margin. S/peer_pingpong/FINDINGS.md:3–11 covers protected memory, rounding and a terminal readout. SQ:510–550 already separates tied and fresh noise. The additions below are the tighter conditions, constructive controls, implementation counterexample and joint laws. No priority is claimed for those earlier results.

## 2 · A — Which errors can a loop absorb?

### 2.1 Three different operators

1. An idealized Muon direction replaces a momentum matrix with its thin polar factor `U V*` on the supported singular subspace. Its nonzero singular values equal one. This bounds one optimizer direction before scaling. An identity polar factor passes a one-hot vector unchanged. Learned weight norms, activation tails, and state Jacobians need independent bounds. No peer momentum, polynomial, aspect scaling or manifold retraction is supplied.
2. For a unit spinor $z\in\mathbb C^2$, the rank-one projector $zz^*$ has trace one and is unchanged by $z\mapsto e^{i\theta}z$. Its Bloch vector is $(2\Re\bar z_1z_2,2\Im\bar z_1z_2,|z_1|^2-|z_2|^2)$. The squared length expands to $(|z_1|^2+|z_2|^2)^2=1$. Conjugation by $U\in SU(2)$ preserves inner products of projectors, hence sphere distances. Both signs of U act identically. Independent channels give a product action. For a nonzero real d-vector, peak/RMS $=\sqrt d\,\|x\|_\infty/\|x\|_2\le\sqrt d$, sharp on a coordinate. Products of intact unit triples also have RMS $1/\sqrt3$. The number 1.732 is consistent with this statistic. The unrestricted 2.62 cannot be that statistic on intact unit triples. No metric was recovered from a rounded number.
3. SQ:54–66 defines a quadratic estimation problem with $H=X^\top X$, $H_a=H+aI$, $a>0$. Differentiating $\|(Z-W)H^{1/2}\|_F^2+a\|Z-\gamma W\|_F^2$ gives $Z_*H_a=W(H+\gamma aI)$. Subtract and expand to get excess $\|(Z-Z_*)H_a^{1/2}\|_F^2$. Multiplier $(\lambda+\gamma a)/(\lambda+a)$ is **one for every mode at γ=1**. Conditioning the solve, biasing a reference and contracting recurrent state are separate operations. SQ:550 even reports FP4 error .0000004766 against the damped reference and .713794 against the original.

The common object worth measuring is the disturbance at each actual store multiplied by its **downstream gain**, in the metric of the decision. It can be small through small injection, low propagation or an insensitive readout. None implies the other two.

### 2.2 Exact robust threshold, including the meaning of “absorb” · O:68–126

Let $x_{i+1}=F_i(x_i)$ and $\hat x_{i+1}=F_i(\hat x_i)+d_i$ in a normed chart. Require a common region containing the tube, $\|d_i\|\le\delta_i$ and $\operatorname{Lip}F_i\le q_i$ there. On a manifold use distances and a post-step displacement bound. For $e_i=d(\hat x_i,x_i)$,
$$
e_n\le Q_{0:n}e_0+\sum_{i=0}^{n-1}Q_{i+1:n}\delta_i,\qquad
Q_{a:b}=\prod_{j=a}^{b-1}q_j.
$$
Triangle inequality gives the one-step recursion. Substitution proves the formula. Scalar maps $F_i(x)=q_ix$ and aligned positive disturbances attain it. Thus for a block with product Q and weighted sum D, the worst-case radius R is preserved at block boundaries **iff** $QR+D\le R$ over this uncertainty class. Check every interior prefix as well. Gains $2,1/4$ with $R=1/8,\delta=1/32$ exit on step one and return to $13/128$.

For constant $q<1$, the sharp uniform radius from zero is $R_\infty=\delta/(1-q)$. A given error e strictly decreases for every allowed disturbance **iff** $\delta<(1-q)e$ in the minimax sense. Equality permits sticking. Repeated injection need not vanish and can exceed one injection. For $q=1$ worst-case drift is linear, for $q>1$ geometric. At a prescribed tolerance R, the robust condition is $\delta\le(1-q)R$. Necessity concerns all admissible maps and disturbances. Particular correlated codecs may cancel. For a time-independent contraction on a complete invariant set the successive differences form a summable geometric series, the limit is fixed by continuity and two fixed points must coincide. With $r(x)=d(Fx,x)$, $d(x,x_*)\le r(x)/(1-q)$. A mean squared residual does not furnish a per-token q. An expanding map $2x$ has zero residual at zero.

A quadratic Lyapunov metric $P\succ0$ certifies q on a convex region if $J_F^\top P J_F\preceq q^2P$ throughout it, by integrating along each chord. For a linear map this is equivalent to $\|P^{1/2}JP^{-1/2}\|_2\le q$ by substitution. State-dependent gates must be differentiated. Freezing the multiplier of $x(1/4+3x/4)$ at a small x can conceal derivative $7/4$ at 1. A finite kick log gain or a negative average log gain cannot replace a uniform estimate. LR:75 and J:460–478 use a .01 radian tangent kick after four refinements and a four-step pooled log gain. **Do not set $q=e^{-.183}$ from the image.**

### 2.3 From code steps to δ

For a signed nearest-even store with step h, clamp endpoints $[l,u]$, each absolute error is bounded by $h/2+\mathrm{dist}(x,[l,u])$ by first clipping. Use h instead of h/2 for truncation. On N unclipped real entries the Frobenius bill is $\sqrt N h/2$. Symmetric W8 with fixed peak A uses $h=A/127$. Q1.15 at scale S uses $h=S/32768$ and $[-S,S-h]$. At +S the error is h. Scales and zero-tensor conventions must be specified. Under unclipped symmetric peak scaling the relative RMS upper bound equals crest/254. It bounds a tensor distortion only.

For $Wx$ let $\|\Delta W\|_2\le b_W$ (the Frobenius bound suffices), $\|\Delta x\|_2\le b_x$, and $\|x\|\le X$. Expand $(W+\Delta W)(x+\Delta x)-Wx$ to obtain
$$
\delta_{\rm lin}\le b_W X+(\|W\|_2+b_W)b_x+b_{\rm bias}+b_{\rm acc}+b_{\rm out}.
$$
Propagate local bills by subsequent Lipschitz factors, including normalization, prior to using section 2.2. A fixed perturbed affine map $A+E$ with unrestricted $\|E\|_2\le b$ has worst gain $\|A\|_2+b$, attained by an aligned leading singular dyad (SQ:544–548). Allow either a multiplicative change plus reference offset or a uniform injection bound, charging each error once. A discontinuous rounding map does not become globally Lipschitz this way.

On the scalar grid with a representable zero fixed point, stored code n stays put under $Q(qn)$, $0\le q<1$, exactly for $(1-q)|n|<1/2$ or equality and n even, away from clipping. For $q=3/4$ codes ±1 and ±2 stick. For $q=1/2$ code 1 ties to 0. This refines a floor expression at half ties. Exact convergence to zero for every integer start on this grid requires $q\le1/2$, since otherwise 1 sticks and for smaller q every nonzero magnitude decreases. Offset equilibria, negative gains and other rounding rules need new tests.

**Feedback.** V:102–117 adds an unchanged previous residual. For affine $x'=Ax+b$, instead store $y'=Q(Ay+b+A\epsilon)$ with $\epsilon'=A(y+\epsilon)+b-y'$. Then $(y'-x')+\epsilon'=A[(y-x)+\epsilon]$. Exact initialization yields store error $-\epsilon'$ at every step. An unchanged residual introduces $(I-A)\epsilon$. For nonlinear F the analog evaluates $F(y+\epsilon)$ and may just preserve full precision. Charge correction bits and arithmetic. V:309–311 excludes streaming feedback. Neither version licenses skipping physical stores in a WY equivalence test.


### 2.4 A sharp cap where bounded spin dynamics really contract · O:128–171

Specify the model before assigning an integrator name. For a fixed field of magnitude B along unit n, take
$$
\dot s=\alpha B(n-(n\cdot s)s)+\gamma_p B(n\times s),\quad \|s\|=1.
$$
Both terms are tangent. With n the north pole, $\dot\theta=-\alpha B\sin\theta$ and $\dot\phi=\gamma_p B$. Hence $z=\tan(\theta/2)e^{i\phi}$ obeys $z'=r e^{i\varphi}z$ over h, $r=e^{-h\alpha B}$, $\varphi=h\gamma_pB$. At B=0 take identity. This is the fixed-axis action of `I−(1−r exp(iφ))uu*` on a spinor ray with u the south component. V:43–62 and C/crystalspinor_model_v1c.py:48–87 implement related factors and a Hopf map. Their fields, mix and readout add derivatives. The peer labels `BoundedLLG`, `SympLLG` and `RK-B` do not supply their updates.

**Exact chord gain.** The inverse chart is $s(z)=(2\Re z,2\Im z,1-|z|^2)/(1+|z|^2)$. Expanding the chord gives $2|z-w|/\sqrt{(1+|z|^2)(1+|w|^2)}$. On $|z|,|w|\le R$, $0<r<1$, each squared radial ratio $(1+x)/(1+r^2x)$ increases. Two distinct boundary points attain
$$
q_{\rm cap}=r\frac{1+R^2}{1+r^2R^2}<1 \quad\Longleftrightarrow\quad rR^2<1.
$$
The north and south poles are both fixed, excluding global strict contraction. South-near chords can expand. True symplectic steps on a fixed even-dimensional phase space preserve the symplectic volume, hence cannot have all singular values below one in a compatible common metric. Damping can be split from precession. Norm preservation of each state alone says nothing about pair distances.

**Exact angular noise threshold.** For cap half-angle $\Theta=2\arctan R$ and a clean unit output, add a Euclidean error of norm at most $\delta<1$ and radially normalize. The worst angular change is $\arcsin\delta$ by the tangent from the origin to the error ball. The clean step reaches at most $2\arctan(rR)$, with equality at the rim. The cap is robustly invariant iff
$$
2\arctan(rR)+\arcsin\delta\le\Theta.
$$
A tangent error in the outward meridian is sharp at the boundary (larger errors can use any smaller accessible angle). For $R=1,r=1/2$, $q_{\rm cap}=4/5$ and $\delta_{\max}=3/5$. In the meridian the rim maps to $(4/5,3/5)$ and subtracting $(0,3/5)$ reaches the equator. For a code box use its enclosing ball, e.g. $\sqrt3 h/2$ without clipping. This last substitution is sufficient. The threshold above is necessary and sufficient for the full ball. For a chord tube use displacement $2\sin(\arcsin\delta/2)$ after normalization. L6 quantizes spinors and mixed stores, so the unit-output hypothesis needs a separate denominator audit. A spinor at zero has no ray.

### 2.5 A concrete evaluation failure and repair · O:173–197,265–363

The split in L:65–115 keeps B's precession out of A's recurrent inputs in real arithmetic, conditional on the shared anchor. Both still share a readout and training loss. A block-diagonal state derivative does not make two parameter gradients orthogonal. For example $(1,1)\cdot(1,-2)=-1$ while private gradients $(1,0),(0,-2)$ have product zero. LP:11's stronger gradient interpretation needs a loss-support test. LR:31–33 has R1 of 100%, 98.83%, **8.98%** and T3 of 81.25%, 100%, 99.22%. The last row is compatible with several training mechanisms. More updates are a test, not an established cure.

**Counterexample.** C/run_l6_split_rtx3080.py:18–27 imports J. J:345–351 groups **weights** in 128s. Activations use `x.abs().amax()` on CPU at J:368–373 or global `torch.aminmax(x)` on the device path at V:510–519. Q1.15 uses whole-tensor input and output scales (J:374–379, V:33–40,487–501). J:418–433 passes a sequence microbatch. A suffix or another row can therefore choose an earlier scale. The event path B:126–144 uses direct linears. Comparing that path without the same codec would conflate operators.

* W8, $p=(3/5,4/5,0)$, suffix p versus $e_1$. With $c=1+2^{-22}$ the second prefix coordinate becomes $4c/5$ versus $102c/127$. No clipping.
* Q1.15, same prefix after Q2.14 gives first coordinate $9830/16384$. Use weight $(1/4,0,5/4)$ and suffix $e_1$ versus $e_3$. Input scale 2 represents the inputs exactly on this grid. The raw prefix dot is $4915/32768$. Output scale jumps from $1/2$ to 2, so the stored result changes to $4916/32768$ by ties-to-even. Small suffix perturbations leave either scale constant. A derivative can vanish on each cell while a finite change crosses the boundary.

**Measured here.** Seed 101, random L6 initialization, one CPU thread, IDs 0…23, add 73 at indices 6…23, four refinements, identical shape. Each of 23 FP32 weighted vector–Jacobian products had an active current input and zero future entries. C/verify_sop27_l6_split.py:77–109 likewise uses weighted projections. Such probes sample the Jacobian. They do not exhaust every logit.

| Mode | Changed prefix logits out of 1,536 | Maximum absolute difference | Top-1 changes / 6 | Row-scale changes after repair |
|---|---:|---:|---:|---:|
| FP32 | 0 | 0 | 0 | original control |
| W8A8 | 1,536 | .009002327919 | 0 | 0 |
| Q1.15 nearest | 892 | .0003051757812 | 0 | 0 |

The alternate implementation with global axes matches the archived tensors bitwise on both inputs. Changing only scale reduction to the final feature dimension keeps the same weight tensors, GEMM shapes, store rules and scans. Both repaired modes also pass an independent companion-row swap. This shows an actual suffix path in the CPU fixture. It supplies no estimate of trained-model optimism, no GPU result and no proof that a particular label leaked. Re-audit LR:106–115's +.005218 nearest and +.000103 W8A8 at 1024 with isolated scales before using them as causal evidence. Whole-channel reductions within a token still couple features, so use branch-private scales where branch independence is asserted. Frozen training-only scales or a serialized causal running peak are alternatives. The latter is part of rollback state.

### 2.6 Rotary key bias

For rotary $R_t$, $R_t(Wh+b)=R_tWh+R_tb$. Equivalently $R_t T_b=T_{R_tb}R_t$ for translation $T_b$. Same-bias commutation requires $R_tb=b$. The stored approximation $\mathcal Q(R_tWh)+R_tb$ confines codec error to the signal. It need not improve every input. At $R=((3,-4),(4,3))/5$, unit-grid rounding of $Re_1$ gives $(1,1)$ while $R\mathcal Q(e_1)=(3/5,4/5)$. At $x=b=(2/5,0)$, $\mathcal Q(R(x+b))\ne\mathcal Q(Rx)+Rb$. Sharing the scale of two quadratures cannot make a square grid continuously rotation equivariant.

See `track-s220-kv2bit-ropebias-had16/run_s220_kv2bit_ropebias.py:1704–1718,1776–1783`, `track-s222-kv-asym-k3v2-had16/run_s222_kv_asym_k3v2.py:1984–1987,2286–2293`. The latter directory's `STAGE1_REPORT.md:16–19` reports PPL 12.251 with the split, 19800.186 without, 5243.755 unrotated and 11.819 with Sylvester. Keep the stronger control. These K/V codec measurements are distinct from W8A8.

## 3 · B — A joint family and a sharper write

### 3.1 What is shared, exactly?

F:126 prints
$$\sum_{j} |v_j\rangle\langle k_j|q_i\rangle = \left(\sum_{j} |v_j\rangle\langle k_j|\right)|q_i\rangle.$$
It specifies distributivity. Declare the time mask, field and adjoint independently. With column queries and $M\in\mathbb C^{d_v\times d_k}$, $M q=\sum_j v_j(k_j^*q)$. The bra is conjugate-linear in k. A dyad has rank one for nonzero factors. It is generally rectangular. A nonzero square dyad is Hermitian iff $v=c k$ for real c, since equality to its adjoint forces equal ranges and real c. A sum need not have rank one. A Hermitian representation of arbitrary M is $\left(\begin{smallmatrix}0&M\\M^*&0\end{smallmatrix}\right)$ acting on $(0,q)$. Its rank is twice the rank of M by the two independent ranges. A Hermitian positive rank-one memory $zz^*$ alone would impose a different retrieval law.

Use the affine family **$M_t=L_t M_{t-1}R_t+B_t$**. Coefficients are known from causal input features or a previous pass. Read $M_t q_t$ for inclusive next-token prediction. For strict pre-write retrieval read $M_{t-1}q_t$ and restrict the query's own information separately. No future input may enter via taps, scale, gates or normalization.

| Instance | L, R, B in this convention | Limitation |
|---|---|---|
| Dirac prefix / additive hazard | $I,I,g v u^*$ with $g\in[0,1]$ | Repeated identical unit writes at g=1 have norm t. |
| Damped, demodulated prefix | $\rho I,I,g v(e^{-i\omega t}u)^*$, query $e^{-i\omega t}q$ | Relative phase is $e^{-i\omega(t-j)}$. A common key and value phase cancels. For $\rho<1$ bounded writes give a geometric bound. |
| L6 A before storage | $\alpha I,I-\beta uu^*,\beta v u^*$ | Real keys and queries are projected, v is packed sphere triples, β is sigmoid. $\alpha_{\rm recip}=1$ disables forgetting. Exact overwrite needs β=1 and a unit key. |
| GDP | Transpose the real GDP state, decay once, then compose the previous row for the ordered marks with no additional decay | Read after the last mark, with query scaling $1/\sqrt{d_k}$. Real GDP keys are normalized as implemented. The actual floating norm matters. |
| Proposed bounded write | $H_v(s),H_u(s),g\zeta v u^*$, $H_w(s)=I-(1-s)ww^*$, $s=\sqrt{1-g}$, $|\zeta|=1$ | Unit u,v. Retain the amplitude separately when coding multisphere values. Gate and carrier must be available causally. |

V:86–99 gives $P=\alpha M,\ e=v-Pu,\ M'=P+\beta e u^\top$ and post-write default read. L:65–81 filters lag and current features. B:88–115 selects chunked or recurrent execution. The local module called Ewald implements a fast-weight recurrence. No reciprocal-space electrostatic summation is needed. L6 A's two heads each use 48×32 reals. C/crystalspinor_model.py:584–598 and L:118–131 give two blocks, four loops and 16-token chunks. V:309–334 stores a separate carry per unrolled block. That is 24,576 bank scalars per stream at default depth, excluding spin, taps and temporary work. At unchanged dimensions complex storage doubles that part.

F:243 literally gives $|\hat{s}_{t+1}^B - \hat{s}_{t+1}^{B \setminus A}|$. An explicit candidate scalar gate is $g=1_{\{\| \hat s^B-\hat s^{B\setminus A}\|_2>\tau\}}$. A vector of absolute differences requires a reduction. Use two predictions at t or delay the write until actual feedback is available. Condition on matched masked inputs. A mask effect can reflect distribution shift, a proxy or confounding. It is not a physical intervention proof.

**Rank/error identity** for unit u and common prior P. The delta and additive writes with the same g differ by $-g(Pu)u^*$. The squared Frobenius discrepancy is $g^2\|Pu\|^2$. The delta increment has rank ≤1, squared norm $g^2\|v-Pu\|^2$ and post-read error $(1-g)(Pu-v)$. A second query w sees exactly $g(v-Pu)u^*w$ as its change. These follow by multiplying the dyad and using $\|ab^*\|_F^2=\|a\|^2\|b\|^2$. The two rules coincide iff $gPu=0$, or after explicitly redefining the written value as an innovation. This is the precise limit of the BTSP identification.

### 3.2 A nearest contractive overwrite and a unique soft extension · O:407–486,1036–1073

Let $\|M\|_2\le1$, u and v unit, and absorb $\zeta$ into v for the proof. For $P_w=I-ww^*$ the unique Frobenius-nearest contraction N satisfying $Nu=v$ is
$$
N_*=P_v M P_u+v u^*.
$$
Indeed $I-N^*N\succeq0$ and its quadratic form vanishes on u, so $N^*v=u$. In bases starting with u and v, N has corner 1, zero off-diagonal row and column and an arbitrary contractive complement. The corresponding complement of M is already contractive. Disjoint squared block errors add, so copying it uniquely minimizes the distance. For $M=\left(\begin{smallmatrix}a&b^*\\c&D\end{smallmatrix}\right)$ the price is $|1-a|^2+\|b\|^2+\|c\|^2$. One-sided overwrite leaves the row $b^*$ alive. With $M=I_2,u=e_1,v=e_2$ its norm becomes $\sqrt2$ whereas $N_*$ has norm 1. That is a strict advantage for a unit-gain interface. The correction can have rank two, as the same example shows. Expanding the projectors groups it as one row and one column, so its rank is at most two.

**Sharp soft law.** Consider $N=H_v(a)M H_u(b)+c\,v u^*$, $0\le a,b\le1$, $c\ge0$, both dimensions ≥2. It preserves the entire operator ball iff
$$c^2\le (1-a^2)(1-b^2).$$
For sufficiency multiply the coisometric row $[H_v(a),\sqrt{1-a^2}v]$, the block diagonal $\mathrm{diag}(M,\lambda)$ and the isometric column $[H_u(b);\sqrt{1-b^2}u^*]$, choosing $|\lambda|\le1$ to give c, with zero if the product vanishes. For necessity choose a swap on two coordinates. The leading block is $\left(\begin{smallmatrix}c&a\\b&0\end{smallmatrix}\right)$ and the determinant of $I-N^*N$ there is $(1-a^2)(1-b^2)-c^2$. To interpolate the corner as $(1-g)M_{11}+g$, require $ab=1-g,c=g$. The determinant becomes $-(a-b)^2$. Thus **the balanced $a=b=\sqrt{1-g}$ is forced within this family**. If s is rounded, cap the actual injected magnitude by $1-s^2$. This guards exact arithmetic on unit factors, leaving factor and store errors to section 2.

For unchanged u,v, the four blocks become $(1+s^2(M_{11}-1),s b^*,s c,D)$ using the previous block names. Successive s multiply, so gates combine as $g+h-gh$. Squared distance to the hard result is $s^4|M_{11}-1|^2+s^2(\|b\|^2+\|c\|^2)$. The untouched D rules out uniform strict forgetting. This construction needs no LayerNorm or RMSNorm. It requires unit directions, e.g. precomputed codewords, a chart with built-in unit range, or explicit normalization with a zero-input no-write rule. “Zero norm” cannot mean a nonzero state of norm zero. A zero initial bank is valid.

**Exact price of repeated labels.** Unit column assignments $NU=V$ are simultaneously feasible for a contraction iff $U^*U=V^*V$. Necessity follows because the Gram difference is PSD with zero diagonal, so every off-diagonal entry vanishes by two-by-two minors. Sufficiency follows by defining the isometry $Ux\mapsto Vx$ on the span (equal squared norms give equal kernels) and zero elsewhere. For orthogonal keys, the hard update retains exactly the last occurrence of each orthogonal label. J:80–117,126–129 samples keys without replacement and values with replacement, as does S/dory2_lyap_su2_probe/su2_llg_ewald_ablation.py:534–549,570–573. With eight keys and sixteen equiprobable labels, indicator summation gives
$$
\mathbb E[\text{fraction surviving}]=\tfrac{16}{8}[1-(15/16)^8]=1732076671/2147483648,\quad
P(\text{all})=(16)_8/16^8=2027025/16777216.
$$
This is an exact-vector statement for that ideal code, **no classification ceiling on L6**. A soft write leaves the old label with amplitude $g s^r$ after r later duplicates. A simpler competitor stores $v/\sqrt m$ on each of at most m orthogonal slots. Its Frobenius norm is ≤1, reading costs gain $\sqrt m$. All-identical labels require that gain for uniform scalar decoding since the unscaled matrix has singular value $\sqrt m$. Report post-amplification noise. This control may win outright.

**Where the price enters.** For distinct orthonormal addresses and a zero bank the unscaled assignment has $MM^*=\sum_\ell n_\ell v_\ell v_\ell^*$, with $n_\ell$ the label multiplicity. Thus its exact gain is $\sqrt{\max_\ell n_\ell}$ for an orthonormal alphabet. The uniform $\sqrt m$ budget covers the worst collision. A decoder using the *actual* multiplicities must obtain them causally and pay for that state. Stratify recall by multiplicity and write order. An all-distinct test cannot see the failure.

### 3.3 From ordered marks to a chunk with an initial state · B2, O:365–422,488–569

Write $F(u,\beta)=I-\beta uu^*$. For unit u it fixes $u^\perp$ and multiplies u by $1-\beta$. Only $\beta=2$ gives the ordinary Householder reflection, $\beta=1$ deletes the direction, $\beta=0$ skips it. Taking $\beta=1-e^{i\phi}$ gives a unitary phase with determinant $e^{i\phi}$. For unnormalized u substitute $\beta\|u\|^2$ in the scalar test. A name attached to a kernel cannot guarantee an isometry.

**Lowering in written order.** Given $F_1\cdots F_j=I-VTV^*$, append on the right. Direct multiplication gives
$$
V'=[V,u],\qquad
T'=\begin{pmatrix}T&-\beta T(V^*u)\\0&\beta\end{pmatrix}.
$$
The off-diagonal term restores $+\beta VTV^*uu^*$. For two packed products replace that column by $-T_1(V_1^*V_2)T_2$ and use diagonal blocks $T_1,T_2$. No division by β or inverse of a factor. True reflections on $e_1,e_2$ give $-I_2$. Four coordinate deletions in dimension four give $\operatorname{rank}(I-\prod F_j)=4$. In general the correction rank is at most the number of columns and can reach the ambient dimension. Fixing chunk width bounds temporary rank. It does not bound total rank by one mark's rank.

For triples in section 3.1, substituting the earlier map into the later gives
$$
(L_2,R_2,B_2)\circ(L_1,R_1,B_1)
=(L_2L_1,R_1R_2,L_2B_1R_2+B_2).
$$
Associativity follows by expanding either bracketing, with identity $(I,I,0)$. Put $L_{t:j+1}=L_t\cdots L_{j+1}$ and $R_{j+1:t}=R_{j+1}\cdots R_t$, empty products identity. Every inclusive prefix is
$$
M_t=L_{t:1}M_0R_{1:t}+
\sum_{j=1}^t g_j\zeta_j (L_{t:j+1}v_j)(R_{j+1:t}^*u_j)^*.
$$
Pack left factors latest first, right factors earliest first. Only **strictly later** factors transport a write. O:411–422 uses self-adjoint right factors to update the column underlying the bra. A general phase factor there would need its adjoint. Computing just the last triple loses all intermediate reads. Use a prefix scan or re-evaluate local prefixes from each incoming carry.

**GDP transpose.** GDP:177–184,295–308,387–403 uses $S_0=\alpha S_{\rm in}$ and $S_j=F_j S_{j-1}+\beta_j k_jv_j^\top$ over real marks. Set $M_j=S_j^\top$. Then $M_j=M_{j-1}+\beta_j(v_j-M_{j-1}k_j)k_j^\top$. Three marks give homogeneous part $\alpha M_{\rm in}F_1F_2F_3$ and bias $\sum_j\beta_j v_j k_j^\top F_{j+1}\cdots F_3$. Decay once, query only the last state with $q/\sqrt{d_k}$. This explains the virtual $3T$ layout. It does not convert the one-sided rule into section 3.2.

**Witnesses.** O uses Python `Fraction` for three balanced events with $s=(1/2,0,3/5)$ and phases $(1,-1,1)$. Both bracketings and compact WY agree entrywise, the right product differs from its transpose and the bias is nonzero. The separate $3\times2$ GDP fixture decays by $7/8$ and uses $\beta=(1/4,1/2,3/4)$. The complex $3\times4$ test (seed 345) checks all seven prefixes from zero, the dilation and norm, then a nonzero initial dyad at a $3+4$ split and recombination. Dropping the initial contribution changes the result by more than $10^{-6}$ in operator norm. Phase WY passes unitarity and the determinant product. Complex comparisons use O's floating tolerances, ordinarily $2\cdot10^{-12}$ absolute.

**Rollback seam.** Save the incoming state and replay the accepted prefix, or retain the exact prefix state itself. The singular factor at $s=0$ precludes general inverse rollback. Rejoining is an algebraic test of that boundary. It does not exercise a device cache. Serialize clocks, filter taps, scales and feedback with the bank. At unit step the rounded sum of two $3/5$ increments is 1, whereas rounding after each gives 2. A different reduction tree can also move a tie. Compare the same stores, accumulator and decision rule.

For fixed coefficients the exact gain of $X\mapsto LXR$ in either spectral or Frobenius norm is $\|L\|_2\|R\|_2$. Submultiplicativity bounds it and the dyad of a leading right singular vector of L and leading left singular vector of R attains it. This gives a block q for section 2.2. State-dependent coefficients require their additional derivatives. The explicit suffix loop is a reference calculation, with quadratic many transports per chunk. It supplies neither a fused implementation nor the speed figures in F.

### 3.4 Every entry of one causal Jacobian · B3, O:572–627

Take six scalar inputs $x_t=t/10$, $1\le t\le6$, $M_0=0$, and
$$
f(x)=\frac{(1-x^2,2x)^\top}{1+x^2},\quad
f'(x)=\frac{(-4x,2(1-x^2))^\top}{(1+x^2)^2},\quad
(u,v,q,s)=(f(x),f(x+1),f(2x),(1+x)/2).
$$
Use the balanced write with phase one and read $y_t=M_tq_t$. For column j put $h=1_{\{t=j\}}$, $\dot s=h/2$, $\dot q=2hf'(2x)$ and differentiate u,v likewise with factor h. With $L=H_v(s),R=H_u(s)$,
$$
\begin{aligned}
\dot H_w &= \dot s\,ww^\top+(s-1)(\dot w w^\top+w\dot w^\top),\\
\dot B &= -2s\dot s\,vu^\top+(1-s^2)(\dot v u^\top+v\dot u^\top),\\
\dot M_t &= \dot L M_{t-1}R+L\dot M_{t-1}R+LM_{t-1}\dot R+\dot B,\\
\dot y_t &= \dot M_tq+M_t\dot q .
\end{aligned}
$$
For $t<j$ each local derivative is zero and the inherited derivative vanishes inductively. Flattening time then output gives the full **$12\times6$** rational Jacobian. All 30 future entries vanish, each current first coordinate responds and the last first coordinate still responds to the first input. Adding $x_{t+1}$ to each available output plants a unit derivative, detected at $(t,j)=(2,3)$. Hence `max_future_grad=0` and `planted_future_grad=1`. Each $\pm10^{-6}$ substitution preserves earlier outputs exactly and central differences match within $10^{-9}$. This is exhaustive for this smooth fixture. A piecewise constant scale can evade a local derivative audit as in section 2.5.

### 3.5 Which phase survives the read? · B4, O:630–701

With $k=(1,i)^\top/\sqrt2$ and $q=\bar k$, $k^\top q=1$ but $k^*q=0$. The map $A=e_1k^*$ fails self-adjointness. Its Hermitian dilation in section 3.1 has rank two and recovers $Ak$ in the upper block. A spinor projector transforms instead by $Uzz^*U^*$, identical for $U,-U$. Treating these memories as interchangeable loses a degree of freedom.

For $z_t=e^{-i\omega t}$ and $M_t=\rho M_{t-1}+v_t(z_tu_t)^*$ put $D_t=z_tM_t$. Then
$$
D_t=\rho e^{-i\omega}D_{t-1}+v_tu_t^*,\qquad M_t(z_tq)=D_tq.
$$
The conjugate in the write fixes the sign. O checks four reads at $\rho=.8,\omega=.73$. The banks differ even when the reads agree. Giving both write factors the same phase erases it. With $0\le\rho<1$ and write norm at most b the state norm is bounded by $\rho^t\|D_0\|+b(1-\rho^t)/(1-\rho)$. Charge each store error in the same sum. A perturbed scalar pole of error at most η admits worst gain $\rho+\eta$. At or above one the uniform geometric guarantee ends.

**Eliminate a coordinate.** For $x'+iy'=(a+ib)(x+iy)$, substitution gives
$$
x_n=a x_{n-1}-b a^{n-1}y_0-b^2\sum_{i=1}^{n-1}a^{n-1-i}x_{i-1}.
$$
Opposite hidden signs give different next x at the same $x_0$ when $by_0\ne0$. O iterates $a=3/5,b=4/5,(x_0,y_0)=(2/3,-3/5)$ for eight steps. Two real coordinates recover the complex trajectory. For an explicit limit let $\Phi_\epsilon=.7I+\epsilon\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and $\Pi_\epsilon(x,y)=x$. When $.49+\epsilon^2\le1$, telescoping powers gives $\|\Pi_\epsilon\Phi_\epsilon^K-.7^K\Pi_\epsilon\|_2\le K|\epsilon|$. The fixed-depth limit is the scalar residual $x'=x-.3x$. Neither that limit nor elimination forces a softmax temperature, RoPE, normalization or a particular feedforward gate (F:85–90).

**Pulse null.** Two real measurements of a freely rotating pair have rows $(1,0),(\cos\theta,-\sin\theta)$, determinant $-\sin\theta$. A nonzero decay multiplier on the second row preserves the rank test. Sampling at multiples of π aliases one quadrature. Conversely two equal-count trains at ages $(2,0)$ and $(1,0)$ give $5/4$ and $3/2$ even in a real scalar leak of $1/2$. Timing sensitivity alone cannot establish resonance (F:103–111). Compare a count, a matched real leak, a phase shuffle and the exact two-real-coordinate implementation.

## 4 · C — Can the loop decide when to stop?

### 4.1 A zero-head sensor and the distance to a tie · C1, O:704–798

F:153–156 reports mean tension $8.07\to1.77$, correlation $-.064\to+.202$ and AUROC $.489\to.589$. The event label, saturation function and sample dependence are missing. A strictly increasing rescaling preserves every strict pair and tie, hence AUROC. Clipping all pairs to a tie yields $1/2$. A change of units alone cannot explain the reported $.100$ gain.

**Operational definition for a new test.** Reuse the same exit and vocabulary head on adjacent refinements. Let $p=\operatorname{softmax}\ell$, $v=\ell_k-\ell_{k-1}$ and use
$$
T_k^2=v^\top(\operatorname{diag}p-pp^\top)v
=\sum_i p_i(v_i-\bar v)^2,\qquad \bar v=p^\top v .
$$
Take $p=p_k$ for a local score. Pair it with the current winner margin. Log the raw score before any smoothing. Predict disagreement with the fixed full-depth target, separately from next-label error or sampled rejection. No trained auxiliary head is needed. Charge any extra exit, vocabulary projection and reduction. A slow causal average may schedule the next proposal. It cannot supply the missing future path.

For an absolutely continuous logit path with $v=\dot\ell$, $\dot p_i=p_i(v_i-\bar v)$, so $T=2\|d\sqrt p/dt\|_2$. Common shifts vanish. In hidden coordinates $h\mapsto Gh$, $W\mapsto WG^{-1}$ preserves logits, hence T, for any invertible G. With $h=(1,1)^\top$ and $G=\left(\begin{smallmatrix}2&1\\0&1\end{smallmatrix}\right)$ a squared Euclidean length changes from 2 to 10. The same holds for a residual transformed as a vector. A hidden norm requires a chosen metric.

**Exact boundary.** Set $r=\sqrt p$ on the positive unit sphere. For unique winner i, the nearest point of the pairwise equality surface for j lies on the normalized orthogonal projection of r onto $r_i=r_j$. Indeed the projection replaces both coordinates by their mean, stays nonnegative and maximizes the dot product there by Cauchy–Schwarz. The removed squared component is $(r_i-r_j)^2/2$, minimized by the runner-up. For that pair the averaged coordinate remains at least as large as every other entry. Thus the closest decision boundary has angle θ with
$$
\sin^2\theta=\tfrac12(\sqrt{p_{(1)}}-\sqrt{p_{(2)}})^2,\qquad
d_{\rm Fisher}=2\theta .
$$
At $r=(6,3,2)/7$ the tie law is $(81,81,16)/178$, squared fidelity $89/98$ and **$\sin^2\theta=9/98$**. A certified remaining Fisher length strictly below $2\theta$ protects the winner. Equality can tie. For endpoint law p′,
$$
2\arccos\langle\sqrt p,\sqrt{p'}\rangle\le\int T\,dt,\qquad
{\rm TV}(p,p')\le\sqrt{1-\langle\sqrt p,\sqrt{p'}\rangle^2}.
$$
The first inequality is spherical arc length. The second factors $p-p'$ into the difference and sum of square roots and applies Cauchy–Schwarz. O samples the speed and path length. A local speed is no upper bound on the remaining integral.

**What top-k hides.** Write $a_i=v_i-\bar v$, retained second moment $A=\sum_{\rm kept}p_i a_i^2$, retained first moment $s=\sum_{\rm kept}p_i a_i$ and missing mass $t>0$. Given actual centering and tail range $[l,u]$,
$$
A+s^2/t\ \le T^2\ \le A-(l+u)s-tlu .
$$
The tail sums to $-s$. Its conditional variance is nonnegative and $(a_i-l)(a_i-u)\le0$. Equality requires a constant tail below or endpoint support above. If $t=0$ the retained sum suffices. With $p=(4,3,2,1)/10$ and $v=(0,0,1,-2)$ the first two contributions and $\bar v$ vanish but $T^2=3/5$. The all-zero vector looks identical there. Renormalizing a shortlist cannot certify full-vocabulary motion.

**When a residual suffices.** For a common autonomous q-Lipschitz map with fixed anchor and complete state, $r_k=\|F(h_k)-h_k\|$ gives
$$
\|h_{k+m}-h_k\|\le R_m=r_k\sum_{j=0}^{m-1}q^j .
$$
Successive increments contract by q when $q<1$ and the finite sum holds for any valid q. O attains it with $q=3/4,m=4$. For a linear exit require $\ell_i-\ell_j>R_m\|W_i-W_j\|_*$ for every rival, using the dual state norm. Under independent logit errors of size ε the sharp robust margin is $>2\epsilon$, by moving the pair oppositely. At equality even the sign of a tie break matters. Include future stores from section 2.2. With scheduled inputs $(0,0,\pm1)$ to $x'=x/2+u$ from zero, the observed residual is zero in both runs and the final decisions $1_{\{x+1/4>0\}}$ differ. A budget change or unobserved carry invalidates the autonomous premise.

### 4.2 Exact gating pays for discarded overlap · C2, O:801–835

Condition on a committed prefix. Let p be the target law and q the **actual** proposal law after temperature, truncation and routing. A proposed i is eligible with conditional probability $g_i\in[0,1]$. The available mass is $a_i=q_i g_i$. The maximal reusable masses $b_i$ and their sum m under exact output marginals are
$$
b_i=\min(p_i,a_i),\quad m=\sum_i b_i
=1-{\rm TV}(p,q)-\sum_i[\min(p_i,q_i)-a_i]_+ .
$$
Every reused mass is bounded by both supplies coordinatewise. Subtraction from ordinary overlap proves the identity. Attain it by keeping an eligible i with probability $b_i/a_i$ (zero on empty supply). On **every** failure, including ineligibility, draw from $(p-b)/(1-m)$ if $m<1$. At $m=1$ no fallback is reached. The emitted mass is $b+(p-b)=p$. A fallback that coincidentally draws the proposal is charged as a redraw. The law is exact without requiring common support.

O exhausts $15^2\cdot3^3=6{,}075$ **laws/gates** on the three-symbol quarter grid and $g_i\in\{0,1/2,1\}$. With $p=q=(1/2,1/2)$ and $g=(1,0)$, keeping the first symbol and drawing fresh p otherwise emits it with probability $1/2+(1/2)^2=3/4$ against target $1/2$. The correct fallback is concentrated on the second symbol. If eligibility depends on a hidden path, compute its conditional supply or condition the whole construction on that path with the correct laws. Observing one realized gate does not reveal all supplies. Exact greedy verification instead uses the target winner and its tie rule.

**CrystalSpec v7 / Dory-2.0.** DE:414–422,734–764 indexes conditioning by both budget and loop number. The $k=2$ trajectory is generally not a prefix of $k=4$. DE:1458–1464,1491–1505 shares the prelude, saves recurrent and convolution state, runs two loops and restores for four on a low margin. Treat a high-margin early exit as an adaptive policy unless the full target transition is certified. DE:1292–1354,1389–1401 separately records speculative history, confirms small margins at $M=1$ and rolls back on rejection. A threshold of .28 is a guard in this code, with no uniform remainder proof here.

Take carries 1 and 2 and report $1_{\{c>0\}}$. Both say one. After subtracting $3/2$ they disagree. Thus even correct acceptance at this position leaves a **cache seam**. To induct over a stream, start in a target-equivalent state, implement the correct conditional token law and restore or recompute a target-equivalent successor for the committed history. Equality of every future conditional law suffices. Bitwise replay of all relevant state with deterministic arithmetic is a stronger test. Include GDP, convolution, valid KV slots, positions, budget, scales and any clock. Keep draw counters consistent with the declared sampling protocol. Equal sampled laws need not give identical random streams.

DB's `fresh_local_e2e` reports 94.44% forced-teacher agreement for one direct-margin setting, 59/256 mismatches for self-speculation with SAM and 41/192 on the strict subset for `lossless_mtp4_L4_M5_plus_sam` (DB:92–99,245–254,327–328,671,755–784). The separate archived block at DB:887,975–987 reports 0/144 strict for the latter. Keep the fixtures separate. Counts of mismatched sequence positions do not isolate the first cause. Compare to repeated deterministic $M=1$ runs and localize the first divergent state before claiming parity or speed.

### 4.3 The transpose depends on the metric · C3/E2, O:838–884

Use the centering tuple in F:235–243. Write $s-\mu_t=Q(x-\mu_s)=y$. If Q is wide with $QQ^\top=I$, then $\hat x=\mu_s+Q^\top y$ redocks exactly and uniquely minimizes centered Euclidean norm. The missing part is $(I-Q^\top Q)(x-\mu_s)$ in $\ker Q$, orthogonal to the lift. For $Q=[I_2,0]$ the centered source $(1,2,5)$ loses squared norm 25. Adding 100 in the third slot is invisible to any score computed solely from that hub code. A tall column isometry recovers a source on its image but projects an arbitrary hub request by $QQ^\top$. A 256-dimensional source cannot cover a 384-dimensional hub linearly.

For full row rank and a source metric $H\succ0$, minimize $z^\top Hz$ subject to $Qz=y$. The normal equation $Hz=Q^\top\lambda$ gives
$$
z_H=H^{-1}Q^\top(QH^{-1}Q^\top)^{-1}y,\qquad
\|z\|_H^2=\|z_H\|_H^2+\|z-z_H\|_H^2 .
$$
The cross term vanishes against the kernel. With diagonal 2 and $H_{13}=H_{31}=1$ as the only off-diagonal entries, $y=(1,2)$ lifts to $(1,2,-1/2)$. A plain transpose is correct for every y under row isometry precisely when H preserves the row space. A minimum-cost lift need not be the original scene.

Fitting also depends on which quadratic term is fixed. For $X=\operatorname{diag}(10,1)$, $Y=e_1$, maximizing the cross term over unit columns selects $e_1$ with squared fit error 81. The feasible $e_2$ costs 2. Whitening or a constant quadratic term is essential for this rectangular reduction. Even after whitening, restricting a real orthogonal fit to preserve a chosen complex structure can cost **8 versus 0** at positive determinant. Section 6.2 isolates that restriction.

## 5 · D — What does analytical symmetry compression buy? · D1, O:933–1033

### 5.1 Parameter accounting and group action

At $C=16$, the three totals in F:187–205 give $1{,}282-1{,}266=16=C$ and $1{,}282-771=511=2C^2-1$. One consistent ledger is 754 common parameters, C precession coefficients and two $C\times C$ neighbor matrices. Removing precession leaves 1,266. Replacing both neighbor matrices by one scalar with precession retained leaves 771. The ledger explains every difference. It cannot identify the 754, the training rule, the padding or even the numerical stencil from the counts. F:205 supplies the analytical nine-point description. Use the 4:1 choice from the earlier strip analysis as a specified test.

Let T be the n-site path adjacency with ones just above and below the diagonal, I the identity, and use zero extension. Write
$$
A=T\otimes I+I\otimes T,\qquad D=T\otimes T,\qquad H=4A+D-20I_{n^2}.
$$
Here A connects axial neighbors and D diagonals. The two tensor generators commute, hence $AD=DA$. Reversal on either axis preserves T and axis exchange swaps the summands of A while fixing D. These generate $D_4$. O checks $P_g^\top H P_g=H$ for all four rotations and each composed with transpose on both boards. Shared channel maps preserve this spatial action. Internal vector reflections require their own transformation law for a cross product.

The corner row of H sums to $4\cdot2+1-20=-11$. For no flux replace the center term by minus the weighted degree, giving $(4A+D)-\operatorname{diag}((4A+D)\mathbf1)$. This still commutes with the group. It changes the operator in the next proof. Reversal on a causal chain instead sends the one-step lower shift S to $S^\top$. A matrix both lower triangular and reversal invariant must be diagonal. The symmetric neighbor sum leaks, whereas $.4I+.6S$ is causal with norm at most one by the triangle inequality.

### 5.2 How many steps to recover even one missing operator?

Consider linear circuits whose only spatial multiplication is H. Allow arbitrary site-independent channel mixes, linear skips and injection of the original input. Induction on depth shows each input/output channel block after K sequential uses is a polynomial in H of degree at most K. Channel mixing takes linear combinations and each multiplication raises degree by at most one. Extra width alone cannot change this bound.

**Exact certificate.** Let e select the first corner, $m=n(n+1)/2$, and let U extract the upper triangle after reshaping a vector as an $n\times n$ board. Form
$$
K_e=[Ue,UHe,\ldots,UH^{m-1}e],\quad b=UAe,\quad
d=\det K_e,\qquad d_j=\det K_e[j\leftarrow b]
$$
with columns numbered from zero. A polynomial representing A must pass this corner test. If $d\ne0$, the coefficients through degree $m-1$ are uniquely $d_j/d$. If also $d_{m-1}\ne0$, every smaller degree fails. Sufficiency requires more than this one vector. O evaluates $\sum_{j=0}^{m-1}d_jH^j=dA$ by integer Horner on the **entire** operator. Fraction-free elimination pivots with sign tracking and checks every division remainder. Nonzero residues certify nonzero integer determinants.

| Board | m | $d\bmod1009$ | $d_{m-1}\bmod1009$ | Least degree for A |
|---|---:|---:|---:|---:|
| $6\times6$ | 21 | 961 | 452 | **20** |
| $8\times8$ | 36 | 782 | 915 | **35** |

These are `BOARD n=6 min_degree=20` and `BOARD n=8 min_degree=35`. Scaling H by $1/6$ only rescales coefficients. Since $D=H+20I-4A$, D has the same minimum degree here. Eight linear steps miss both exact operators despite exact symmetry. This argument does not bound approximation error at depth eight, trained nonlinear LLG, position-dependent mixing, a second spatial channel or a different boundary.

### 5.3 Cost of a single tied stencil

Let U,V now be desired axial and diagonal channel maps. Compare only neighbor terms or give both arms an independently adjustable center. Disjoint supports give $\langle A,D\rangle_F=0$ and ordered counts $N=\|A\|_F^2=4n(n-1)$, $J=\|D\|_F^2=4(n-1)^2$. For $B=16N+J$ and $G=(4NU+JV)/B$, completing the square gives
$$
\begin{aligned}
\|A\otimes U+D\otimes V-(4A+D)\otimes Q\|_F^2
&=N\|U-4Q\|_F^2+J\|V-Q\|_F^2\\
&=\frac{NJ}{B}\|U-4V\|_F^2+B\|Q-G\|_F^2 .
\end{aligned}
$$
The first price vanishes exactly at $U=4V$. Restricting Q to $gI_C$ adds $B\|G-(\operatorname{tr}G/C)I_C\|_F^2$ at the optimum by orthogonal projection. Restricting instead to rank r adds $B\sum_{j>r}\sigma_j(G)^2$ by truncated SVD. The rational two-channel checks cover the square and scalar decompositions, with a numerical rank-one check. A fixed coupled center, biased input covariance or quantized factors change the objective. Orthogonality in operator space is no arena guarantee.

**Comparator.** The reported $72/90=80\%$ uses one-ply value against ConvResNet. The $77.5-63.3=14.2$ pp comparison uses Oracle(d1) and varies γ. Two policies matching opposite halves of a uniformly weighted two-state test each score $1/2$, yet from the first state alone one wins and the other loses (O:825–832). Pair openings, colors, opponent, search work and legal moves before attributing a rollout change to precession.

## 6 · E — What changes when the same operator is measured twice?

The prior results in section 1 supply the baselines. The contributions here are the phase-dependent optimum under a specified replay law, the penalty left after an orientation check and a finite-view counterexample to transferring a plug-in estimate across evaluation laws. These are local additions relative to D, F, EX, SQ and the cited peer rounds. No new general spectral theorem or global priority is required.

### 6.1 Which ridge survives replay? · A4/E1, O:199–262

Use independent zero-mean sign pairs $(w_0,w_1)$ and $(e_0,e_1)$ with lag correlations μ and ν. Their joint mass is $(1+\mu w_0w_1)(1+\nu e_0e_1)/16$. Let $S=rw_0+w_1$, $E=re_0+e_1$. Estimate S by $(S+E)/(1+a)$ for $a\ge0$. This is a scalar unit-curvature shrinkage test. Section 2.1's $\gamma=1$ reference would leave the center unchanged.

Put $G(t)=1+r^2+2rt$, $A=G(\mu)>0$, $B=G(\nu)$. Independence removes the cross term, giving
$$
R(a)=\frac{Aa^2+B}{(1+a)^2},\qquad
a_*=\frac BA,\qquad
R(a)-R(a_*)=\frac{A(a-a_*)^2}{(1+a)^2(1+a_*)}.
$$
The last equality proves uniqueness including $B=0$. For $\mu=1/2,\nu=0$, $r=+1/2$ gives $A=7/4$, $r=-1/2$ gives $A=3/4$ and both have $B=5/4$. The optimal ridges are **$5/7$ and $5/3$** at identical absolute gain. Matched correlations give 1. O sums the 16 sign configurations for each tested law, including fully tied pairs. If $A=0<B$ the infimum is approached by discarding the observation. With both zero every choice ties.

For stationary covariance $t^{|i-j|}$ and weights $(\rho e^{i\phi})^j$, $0\le\rho<1$, $|t|\le1$, the corresponding infinite energy is
$$
G_\infty(t)=\frac{1+2\Re\sum_{j\ge1}(\rho t e^{i\phi})^j}{1-\rho^2}
=\frac{1-\rho^2t^2}{(1-\rho^2)(1-2\rho t\cos\phi+\rho^2t^2)}.
$$
Group the absolutely convergent double sum by lag and sum the diagonal geometric progression. O compares 80 terms per axis at $\rho=1/2$ for three phases and four correlations. With unequal variances include them in A,B. With correlated error a term $-2a\Re\mathbb E[S\bar E]$ enters the numerator. A deterministic quantizer can easily violate independence. Measure the cross term and the held-out replay risk before moving any SiliQuant damping constant.

### 6.2 Positive orientation still permits conjugation · C3/E2, O:863–884

For centered whitened real pairs $x,y\in\mathbb R^{2d}$ let $C=\mathbb E[yx^\top]$. Orthogonal R has squared error $4d-2\langle C,R\rangle_F$. The unrestricted optimum uses the nuclear norm $\|C\|_*$ by SVD. Fix the same orthogonal complex structure $J=\left(\begin{smallmatrix}0&-I\\I&0\end{smallmatrix}\right)$ on both sides. The map $C\mapsto-JCJ$ is a self-adjoint isometric involution. Its positive eigenspace commutes with J, the negative one anticommutes. For the restricted fit $RJ=JR$ write
$$
C_+=(C-JCJ)/2,\quad C_-=(C+JCJ)/2,\qquad
\Delta_{\mathbb C}=2(\|C\|_*-\|C_+\|_*).
$$
Indeed every allowed R is orthogonal to $C_-$. The upper bound $\langle C_+,R\rangle_F\le\|C_+\|_*$ is attained by realifying a unitary polar factor of the complex matrix represented by $C_+$. Complete the singular bases if needed. Each complex singular value occurs twice in real coordinates. This proves the stated excess over the unrestricted orthogonal optimum.

Take $d=2$, $y=Cx$ with $C=\operatorname{diag}(1,1,-1,-1)$. It is orthogonal with determinant **+1**, so even $SO(4)$ achieves zero error. It conjugates both complex coordinates, $CJ=-JC$, hence $C_+=0$. Every unitary fit costs **8**. The control $y=x$ costs **0** under both rules. O also checks eight numerical polar fits at seed 346. This separates real chirality from preservation of a *fixed* complex structure. Reversing the target convention for J changes the test. The cost has no semantic interpretation without paired features, compatible whitening and a reason to preserve that J.

### 6.3 The positive-pair spectrum and the wrong evaluation law · E3, O:887–930

**Baseline from P:941–958,969–986.** For a finite symmetric positive-pair law Π with positive marginal p write $D=\operatorname{diag}p$, $K=D^{-1/2}\Pi D^{-1/2}$. Center and whiten k features under p. Their weighted columns V satisfy $V^\top V=I$, $V^\top\sqrt p=0$. The pair loss is $2k-2\operatorname{tr}(V^\top KV)$. In an eigenbasis on $\sqrt p^\perp$ each eigenvalue receives weight between zero and one and the weights sum to k. Filling the largest k attains the minimum $2\sum_{j=1}^k(1-\mu_j)$. A strict cut gap fixes the subspace up to basis. A tie across the cut permits inequivalent choices.

Let $K_t=\tfrac12\left(\begin{smallmatrix}1+t&1-t\\1-t&1+t\end{smallmatrix}\right)$. On four uniform states $K_{1/2}\otimes K_\beta$ gives eigenvalues $1,1/2,\beta,\beta/2$ on the constant, scene sign z, nuisance sign n and zn. At width one, nuisance wins for $\beta>1/2$ in the tested range, ties at equality and loses below. The scene's pair MSE is 1 while the scene/nuisance alignment error is 2 even after choosing the better sign. A bad positive law can select nuisance under perfect whitening. Soft regularization, finite training and a different pairing need independent analysis.

**Pooled finite law.** Draw a scene uniformly and one of its V views uniformly. Let X denote centered, pooled-whitened features in $\mathbb R^k$, $m=\mathbb E[X\mid{\rm scene}]$, $M=\mathbb E[mm^\top]$. For any centered whitened scene-only target Y, with rotation absorbed into Y,
$$
\mathbb E\|X-Y\|^2=2k-2\operatorname{tr}\mathbb E[mY^\top]
\ \ge\ 2k-2\operatorname{tr}\sqrt M .
$$
In the eigenbasis of M, coordinatewise Cauchy–Schwarz bounds each correlation by $\sqrt{\lambda_j}$. For invertible M the choice $Y=M^{-1/2}m$ attains equality. O's full-rank fixture repeats each of the four sign pairs twice and flips its second coordinate on the third view, giving $M=\operatorname{diag}(1,1/9)$. This is a sharp statement for the **same pooled law**. The optimum over actually available target encoders can be worse.

**Finite correction and view selection.** P:1042–1045 describes subtracting one fifth of within-image covariance, clipping eigenvalues and comparing a first-caption pairing. With the same $V\ge2$ views per scene and mean within-scene sample covariance W (divisor $V-1$), pooled whitening implies
$$
I=M+\frac{V-1}{V}W,\qquad M-W/V=\frac{VM-I}{V-1}.
$$
This follows by expanding about each scene mean. Correcting sampling variance to estimate a population quantity changes the finite matrix. Clipping it does not restore the identity for M.

Take two equiprobable scenes $z=\pm1$, views $z(1,1,1,-1,-1)$ and target z. Each view is already centered and whitened. The mean is $z/5$, $M=1/25$, $W=6/5$ and $M-W/5=-1/5$. Clipping gives zero. The plug-in lower-bound expression gives **2**, the best pooled error is **$8/5$** (two sign disagreements at cost 4 each over five views), and first-view error is **0**. O enumerates every sign pattern for $V=2,\ldots,8$ and obtains $2(1-|\bar s|)$ for the pooled optimum with mean sign $\bar s$. The discrepancy already exists before choosing the first view. It refutes a deterministic finite-sample guarantee for that substitution. It leaves the population result under its own hypotheses and the reported empirical observations intact.

### 6.4 Controls that change the verdict · X1, O:1036–1072

* **Order and duplicates.** Two hard writes to the same key return e or f according to which came last. Eight distinct coordinate bindings give $I_8$. Four different coordinates carrying the same label give first-slot amplitude $(1-s^2)s^i$ after i further writes at $s=1/2,3/5$. Reversal is an active control even though composition is associative.
* **Rounding.** At a saturated corner and $s=3/4$, independently coding $g=1/2$ yields $s^2+g=17/16$. The allowable magnitude is $7/16$. Round the injection inward relative to the stored s. Clipping the final state changes the operator.
* **Coupling.** For a nonnegative two-component gain bound $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ with $a,d<1$, a strict weighted maximum-norm contraction exists iff $(1-a)(1-d)>bc$. For positive weights require $b w_2<(1-a)w_1$ and $c w_1<(1-d)w_2$. Their ratio intervals intersect exactly under that inequality, with zero couplings dropping a constraint. For $a=d=1/2$, $b=c=1/3$ passes and $2/3$ fails. Failure rules out this comparison certificate. A loose bound can hide a stable system.
* **Comparators and causality.** Shared loss can give gradient product $-1$ where private supports give 0. Disjoint point masses have zero reusable overlap even after both states settle. The two M3 W8A8 entries differ by $.0009$, both displayed architecture gaps equal $-.007$, and the AUROC change is $.100$. These arithmetic controls leave optimizer attribution open. Require the active past, planted future and finite suffix controls in sections 2.5 and 3.4 on the actual precision path.

## 7 · SOP-27 recursive why-peel and T1–T4 bedrock limits

Start with the apparent win. Ask which comparison selected it (T1), which operator survives a change of representation (T2), and which inverse, null or adversarial input breaks the stronger reading (T3). Stop at the narrow claim that survives both directions (T4). These are the four audit questions in [S/BRIEF_WHYPEEL_QUOTIENT_LP_RECURRENCE.md](../BRIEF_WHYPEEL_QUOTIENT_LP_RECURRENCE.md), lines 17–21. The T numbers here are separate from L6 task IDs.

| Theme | T1 · selection or harness | T2 · bare operator | T3 · inversion or null | T4 · certified bedrock and Law 4 stop |
|---|---|---|---|---|
| A · absorption | Zero clipping and FP32 gradients missed a suffix channel. | Propagate each store through the remaining gains. | Change only a suffix, cross an even tie, move below the equator. | $QR+D\le R$ is sharp for the block uncertainty class. Fixed-axis cap gain $4/5$ and ball limit $3/5$ hold at the stated hemisphere fixture. No global learned q or trained score follows. |
| B · binding | Distinct labels and zero initial carry hide losses. | Compose ordered left and right factors with a transported affine drive. | Swap writes, repeat a label, omit the initial dyad or round inside a chunk. | Unit-gain interpolation forces balance in the stated family. Gram equality limits exact unit bindings. WY needs known factors and matching arithmetic. No class-accuracy ceiling, lossless inverse or runtime win follows. |
| C · stopping | A selected AUROC or correct token hides the tail and successor. | Bound remaining decision motion, conserve conditional probability and preserve the target transition. | Same residual, opposite terminal input. Same token, different next carry. Same hub, different source. | Fisher distance protects a winner with a strict path bound. Gated overlap is sharp given actual supplies. A weighted lift minimizes its specified norm. No unconditional halt, cache parity or recovery of a kernel component follows. |
| D · symmetry | Parameter totals, static accuracy and paired play select different effects. | Restrict linear spatial paths to polynomials in H. | Test the corner for necessity and every entry for sufficiency. | Degrees 20 and 35 apply to A on these zero-padded boards. The compression identity prices Frobenius error. Neither covers nonlinear play, changed boundaries or search gains. |
| E · transfer | Matching a marginal, determinant or first caption hides the law being averaged. | Compare transported covariance, a projected cross moment and conditional scene means. | Flip the pole, conjugate both channels, select a different view. | $B/A$ requires uncorrelated signal and error in the replay loss. The excess squared error of 8 fixes J and whitening. The pooled inequality uses one evaluation law. No codec optimum, semantic alignment or population rejection follows outside those conditions. |

**Halt at the stated claim.** The exact witnesses, numerical checks, initialized CPU test and archived model scores answer different questions. A finite checker can falsify an implementation or exhibit equality. The universal parts above rely on the deductions and their hypotheses. The table certifies no generalization, hardware throughput, discovery priority or N2 promotion.

## 8 · Ranked next-generation builds and convergence roadmap

**Stage-1 decision rule.** The following are proposed experiments and kill gates. D:170–177 supplies several inherited targets. The remaining thresholds are proposed here before looking at a new result. Freeze data order, splits, decision rules, arithmetic and budgets. Use paired runs, count rejected work and report uncertainty over independent prompts, scenes or openings. A failed correctness control stops the relevant equivalence claim even if throughput improves.

### 1. Isolate every activation scale · CrystalSpinor v2, `Moissanite-Labs/weft` and SiliQuant

**Operator.** $A_{bt}=\max_c|x_{btc}|$, $Q_{bt}(x)=h(A_{bt})\,\operatorname{clip}(\operatorname{RNE}(x/h(A_{bt})))$, with J's separate W8 and Q1.15 step, endpoints and zero rule. Change only the reduction axes at existing activation stores. Preserve weight groups and physical stores.

**Control and kill.** First reproduce the archived global reduction at seed 101. Swap suffixes and companion rows at fixed shape, including cuts around the 16-token boundary. Match FP32, frozen calibration and row scales on the same checkpoints. Reject any repaired path with a changed prefix bit, nonfinite value, inactive planted control or out-of-range store. Only then rescore 256/1024. Withhold W8A8 promotion if the paired upper 95% bound on 4× excess exceeds $.005$ bpb. Report Q1.15 separately.

### 2. Price collisions before merging channels · CrystalSpinor v2, `Moissanite-Labs/weft`

**Operator.** $M'=H_v(s)MH_u(s)+g\zeta vu^*$, $g\le1-s^2$, unit directions. Start with $\zeta=1$. Add the demodulated carrier only after the real comparison.

**Control and kill.** Match A and B widths, FFN expansion, clock, taps, bytes and updates. Compare unscaled delta, $v/\sqrt m$ delta with charged read gain, balanced write and the split L6. Bucket distinct, repeated and all-equal labels. Kill a unit-ball claim on any exact excess or stored excess beyond its declared error bill. Drop the candidate if it fails to improve repeated-label recall over the scaled control at matched noise and cost. For a full replacement require $T=256$ bpb below 2.76 and both recall and algorithmic OOD accuracy above 95% on each of 101, 202 and 303. Use a two-real-channel null for any phase advantage.

### 3. Schedule proposals without changing the target · Dory-2.0 / CrystalSpec v7, `Moissanite-Labs/quant`

**Operator.** Choose draft length from $(T_k,\ell_{(1)}-\ell_{(2)})$. Keep $b_i=\min(p_i,q_i g_i)$ and redraw the residual as in section 4.2 for sampling. For greedy decoding verify against deterministic $k=4,M=1$ and replay the accepted target prefix.

**Control and kill.** Match proposal count against direct margin, entropy and shuffled tension. Score full and tail-bounded sensors against the same target. Force every rejection index, empty support intersections and near ties. Kill on any rational law mismatch, greedy mismatch or unexplained committed-state divergence. Drop the scheduler if it cannot beat margin-only verified tokens/s including sensor and rollback cost. Retain D's separate targets of at most 1.60 ms per proposal and at least 3.3 emitted tokens/cycle. A faster approximate exit belongs in its own arm.

### 4. Lower the same GDP weights · `Moissanite-Labs/kernels` with the Dory-2.0 engine in `quant`

**Operator.** Pack $S_{\rm out}=\alpha F_3F_2F_1S_{\rm in}+B_3+F_3B_2+F_3F_2B_1$ with $B_j=\beta_jk_jv_j^\top$. Scan affine pairs and save the exact prefix boundary.

**Control and kill.** Use recurrent GDP and FLA virtual $3T$ with identical weights, decay, read timing, layout conversions and stores. Sweep $d_k=64,d_v=32$, three marks, $T=128,256,512,1024,2048$, ragged ends and nonzero carries. Reject a maximum absolute prefix or state error above $10^{-11}$ in FP64 or $10^{-5}$ in FP32, any deterministic decision mismatch or failed rollback. Require at least 10% lower median latency or peak memory at matched work without worsening the other. Run this comparison independently of the scheduler.

### 5. Calibrate ridge against replay · SiliQuant, `Moissanite-Labs/quant`

**Operator.** For frozen downstream weights h estimate $a_*=(h^*\Sigma_e h)/(h^*\Sigma_w h)$ on calibration data under section 6.1's assumptions. Record the signal/error cross term, denominator and original-weight loss.

**Control and kill.** Hold codebook, calibration size, bit budget and replay length fixed. Compare the static ridge, matched-correlation $a=1$, phase reversal and shuffled errors. Require the exact $5/7,5/3,1$ fixtures. Reject the ratio rule when the cross term invalidates its risk model or when the paired upper 95% bound on held-out replay MSE difference versus the best calibration-selected static control is nonnegative. Report task loss as a separate veto if it worsens.

### 6. Keep an axial escape path · Rust edge, proposed `crates/cerebro-infer`

**Operator.** $Y=HXG+AXR$ with a free sitewise center. For desired neighbor maps U,V choose $G=V,R=U-4V$ and absorb the center correction. Compress R by truncated SVD only after measuring its tail.

**Control and kill.** Compare the 771-parameter scalar hypothesis, a free matrix G, low-rank R and the full two-path reference with the same boundary. Test all eight actions, corners, constants, aligned q8 loads and scratch reuse. Reject FP32 discrepancies against each arm’s own reference or equivariance errors above $10^{-6}$ on normalized fixtures, or any hot-loop allocation after warm-up. Benchmark quantized error separately. Drop the extra path if it cannot reduce held-out error at the fixed latency budget. Pair 6×6 training with unseen 8×8 tests and keep zero-ply and one-ply results separate.

### 7. Audit the geometry of paired features · `transverse-interp` / `Moissanite-Labs/interp`

**Operator.** Compute $K=D^{-1/2}\Pi D^{-1/2}$, $C_+=(C-JCJ)/2$ and $M=\mathbb E[mm^\top]$ on versioned pair IDs. Report cut gap, real and complex fit costs, pooled error and first-view error separately.

**Control and kill.** Split by underlying change or scene before pairing diff↔trace and recaption↔note. Compare matched positives, nuisance-preserving pairs, shuffled IDs and next-token features at the same width. Reject the audit if it misses the $\beta=1/2$ crossing, $8/0$ conjugation control or $2,8/5,0$ view split. Drop a shared-subspace claim at a closed cut gap. Require a held-out retrieval gain of at least 5 pp over the strongest matched null on both pair types before transferring the dock.

### 8. Test minimum-cost goals on the edge · proposed `crates/cerebro-infer` with `transverse-interp`

**Operator.** $\hat x=\mu_s+H^{-1}Q^\top(QH^{-1}Q^\top)^{-1}(s-\mu_t)$ for wide full-row-rank Q. Precompute the lift, keep the centering tuple and declare unreachable components for tall maps.

**Control and kill.** Compare the Euclidean transpose, weighted lift and a kernel perturbation with identical hub code. Reject any feasible normalized FP32 round trip above $10^{-6}$ or a nonzero change in hub code under a pure kernel perturbation beyond that tolerance. Drop the weighted version unless held-out H-cost falls at equal hub error without reducing downstream goal success. Report memory and warm-path allocation separately. This is a proposed port of the specification in F, with no peer Rust benchmark presumed.

**Convergence order.** Gate 1 precedes quantized score comparisons in 2 and 5. Freeze 3 and 4 separately before combining them and repeat the cache audit after composition. Use 7 to choose which geometry 8 must preserve. Build 6 can proceed independently. If the simple matched control wins, keep it.

### Reproduction boundary

From R with NumPy available in the selected interpreter, the five standalone invocations used for the [receipt](STAGE2B_ASTRA_RECEIPT.md) are

```bash
for run in 1 2 3; do
  CUDA_VISIBLE_DEVICES="" python3 -I -B verify_peer1224_astra_stage2b.py
done
CUDA_VISIBLE_DEVICES="" python3 -I -O -B verify_peer1224_astra_stage2b.py
CUDA_VISIBLE_DEVICES="" python3 -I -B -W error verify_peer1224_astra_stage2b.py
```

All five produced the saved 17-line stdout byte for byte, exit 0, empty stderr, **14 groups / 20,769 checks / 0 failures**. O:1075–1099 counts A4/E1 and C3/E2 once each. The optional `CUDA_VISIBLE_DEVICES="" python3 -I -B verify_peer1224_astra_stage2b.py --live-l6` additionally needs PyTorch and C. Section 2.5 records that earlier initialized-weight run. Its extra group and stdout are outside this parity hash.
