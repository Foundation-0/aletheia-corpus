# LPI-205 · What a behavioral fingerprint can recover

**Master SOP-25 × SOP-27 synthesis · 20 December 2026 · 28 portals · Law 5**

**Why does `muat` work at all?** A fixed panel gives different networks the same questions. If the answers discard implementation differences and retain the distinctions that matter for a target, a small readout can transfer. ProbeX even supplied four examples *per class*. That makes class membership a plausible observable. A model that can read the answers still faces a second problem when asked to build a network. It must choose realizable weights for every answer, possibly continuously. **These demands can separate all the way from zero error to unit error with exactly the same information.**

**What should change?** Before buying decoder capacity, measure the best target prediction from the panel, the best reconstruction in the receiver with the target revealed, and the cost of requiring a stable choice of weights. In the dense Qwen replay the strongest positive diagnosis is the limited span of a particular dictionary. No reported large-model run identifies an irreducible fingerprint collision or a topological lower bound.

| Surprise | Prior expectation that broke | Decision after the sieve |
|---|---|---|
| A · `muat` | Good rankings or steerable representations should yield working weights. | Specify the target and admissible receiver. Try a Gram output or signed reading before increasing decoder width. |
| B · Glimmer | An exact real symmetry should survive storage. | Test the commutator with rounding at each boundary. Preserve the failed gate. |
| C · loops | More visits to a block should mean more useful computation. | Intervene on the carried state at fixed compute and score the change against a matched control. |
| D · verification | An external checker or trace should settle correctness. | Ask which mistaken systems would produce the same receipt. Test rejection of valid cases as well as acceptance of invalid ones. |

**Reading key.** `T4 CERTIFIED` means a stated implication under its hypotheses, or an explicitly bounded finite check. `REPORTED` attributes measurements to a source. `CHECKED HERE` marks small local audits described below. `FALSE_BEDROCK_SUSPECT` means a proposed necessity has no sufficient certificate. `NO_MAP` means the claimed transfer lacks the required operator. None of the six preregistrations in section 6 has been executed as a study.

The five [A](RECEIPT_BATCH_A.md), [B](RECEIPT_BATCH_B.md), [C](RECEIPT_BATCH_C.md), [D](RECEIPT_BATCH_D.md) and [recovery](RECEIPT_COPS_RECOVERY.md) receipts were read with [A full](REPORT_BATCH_A_MUAT_LOOPED_MANIFOLD.md), [B full](REPORT_BATCH_B_GLIMMER_POSTTRAIN.md), [C full](REPORT_BATCH_C_VERIF_HARNESS.md), [D full](REPORT_BATCH_D_PAPERS_SILICON.md) and [recovery full](REPORT_COPS_RECOVERY.md). The register in section 5 counts 5 + 7 + 8 + 7 + 1. Maya is a nested implementation. Batch B explicitly leaves exhaustive K-11 and outbound coverage open. Source paths are relative to this directory unless prefixed by `expedition/` or `Projects/`.

## 1. Surprise A · Five recursive questions for `maximus-powers/muat`

For this section `M` means `muat_repo` at `1899482`, `P` means `M/05_papers/paper1_muat`, and `D` means `M/03_weight_decoding`. Distinguish the paper, Lean declarations and measurements. The audit file `M/01_foundations/B_theory/QuadraticWidth/Audit.lean:5–11` requests axiom reports including the imported Borsuk–Ulam theorem. This review inspected statements and arguments. It did not rebuild Lean, infer axiom freedom from missing placeholders, or extend the formalization to the experiments.

### L1 · Why can a coordinate travel between architectures?

Let $f_\theta$ be the realization, $O(\theta)=(\phi_i(f_\theta))_i$ a panel of functionals, and $T$ the property requested. Then $f_\theta=f_{\theta'}\Rightarrow O(\theta)=O(\theta')$. A group action preserving realization is sufficient. The orbits need not exhaust realization classes, and equal panel outputs can merge different functions. For compact subjects and continuous readings, the quotient by *equal readings* is homeomorphic to the fingerprint image by compactness and Hausdorff separation. A continuous target descends precisely when constant on those fibers. See `M/01_foundations/B_theory/ProbeTomography/ProbeTomography/Proofs.lean:60` and the restricted-profile factorization in `M/01_foundations/B_theory/ClassicalGeometry/ProbeNerve.lean:80`.

- **T1 · Prototype.** Concept-Targeted used 400 class-indexed CIFAR-100 training images, possible subject-training overlap, eight logit statistics and a shared 9,098-parameter MLP. Across 80 fresh targets per direction, macro membership AUC was 0.9311 ResNet→DINO and 0.9099 in reverse versus 0.5046 and 0.4998 from selected weight comparators. This tests a particular property with informative questions. It does not identify training histories. `M/02_behavioral_fingerprinting/D_reproduced_medium_experiments/probex/README.md:3–43`.
- **T2 · Basis.** Permuting logit columns leaves those features unchanged. Temperature can move them. A raw hidden unit changes under permutation or reciprocal hidden rescaling even when outputs agree. Test a function-preserving reparameterization before treating a neuron profile as an invariant.
- **T3 · Inversion.** A constant panel also factors through realization. For a nonconstant target it can be useless. Compare class-indexed, class-scrambled and unrelated panels at fixed budget, holding out subject families.
- **T4 · CERTIFIED.** Factorization holds for realization-derived observations. Universal informativeness of activations is `FALSE_BEDROCK_SUSPECT`. The empirical alignment of this panel with membership explains why a ranking signal is plausible.

### L2 · Why can information disappear even with an unlimited readout?

Use a compact metric task space $J$, continuous $O:J\to Y=O(J)$ and $T:J\to B=C(K,\mathbb R^d)$ for compact metric $K$, with coordinate sup norm. Set $\mathcal E(A)=\sup_j\|A(Oj)-T_j\|_\infty$, $\Delta_{ij}=\|T_i-T_j\|_\infty$, $s_{ij}=d_Y(Oi,Oj)$. The exact answers in `P/recovery.tex:10–72` are

$$
E_{\rm obs}=\inf_A\mathcal E(A)=\tfrac12\max_{Oi=Oj}\Delta_{ij},\qquad
E_L=\inf_{\mathrm{Lip}(A)\le L}\mathcal E(A)=\tfrac12\max_{i,j}(\Delta_{ij}-Ls_{ij}).
$$

Why equality? The triangle inequality forces $\Delta\le 2e+Ls$. The coordinate envelope $A(y)_k(x)=\max_j[T_j(x)_k-Ld(y,Oj)]-e$ attains the slope bound. At equal readings, intersect coordinate intervals and use continuous insertion for the unrestricted optimum. The diagonal gives zero if all other differences are negative.

- **T1 · Bug versus missing information.** Test exact collisions with known targets after deterministic replay. Distinct floating records on a finite zoo admit a lookup table, hence empirical $E_{\rm obs}=0$ there. Poor generalization remains possible.
- **T2 · Metric.** An equilateral unit triangle on one fiber has Euclidean radius $1/\sqrt3$, above $1/2$. AUC, KL, mean squared action error and uniform coordinate loss are different estimands. An invertible panel transform preserves exact fibers but changes distances unless the metric is transported too.
- **T3 · Quotient.** For noise boxes of radius $\rho$ in $\ell_\infty$, replace $s$ by $(s-2\rho)_+$. For $T(u)=(u_1+1)^2$ at $\pm e_1$, ordinary quadratic probes agree, targets are 4 and 0, error is at least 2. Add signed $u_1$ and it vanishes. By contrast $T(u)=uu^\top$ was constant already. `P/recovery.tex:82–117`.
- **T4 · CERTIFIED.** A witnessed collision with $\Delta>2\tau$ kills tolerance $\tau$ at fixed observation. A near collision needs a justified noise set or a bound on the **behavioral** slope. A nearest-neighbor distance chosen after seeing errors supplies neither.

### L3 · Why does successful prediction fail to produce a model?

Fix a continuous receiver $R:W\to B$. The feasible sets shrink in order.

$$
E_{\rm obs}\ \le\ E_{\rm rep}=\inf_{H:Y\to W}\mathcal E(R\circ H)
\ \le\ E_{\rm sel}=\inf_{H\in C(Y,W)}\mathcal E(R\circ H).
$$

An actual trained error also includes the price of the chosen hypothesis class, finite data, optimization and generalization. With one uniform metric the two nonnegative differences telescope. Only $E_{\rm sel}-E_{\rm rep}$ isolates continuity. Changing a score between stages breaks even that comparison.

Why finite mixtures? A candidate answer with slack works over an open neighborhood of readings. Compactness yields a finite cover. A partition of unity blends those answers in behavior space. A continuous weight rule must still implement that blend. For a fixed nonempty receiver family let $S=\inf_R E_{\rm sel}(R)$, $M_b(p)=\sum_i p_i b_i$ on the full simplex, $\mu(b)=\inf_{R,H\ {\rm continuous}}\|R\circ H-M_b\|_\infty$ with one receiver per problem, and $E_b$ the best unrestricted convex-hull error. Then

$$
E_{\rm obs}\le S\le E_b+\mu(b),\quad
\sup_{J,O,T}(S-E_b)=\mu(b),\quad
\sup_{J,O,T}(S-E_{\rm obs})=\sup_{m,b}\mu(b).
$$

The reverse test takes $O=\mathrm{id}$ on the simplex and $T=M_b$. This is the Meta-UAT of `P/mixtures.tex:11–55,58–100`. A single certified positive $\mu$ refutes universality. Passing finitely many lists or sampled mixture points cannot establish the universal quantifier.

- **T1 · Capacity.** Give the decoder the correct target and solve the best-in-dictionary projection before fitting the fingerprint map. A high oracle residual localizes a receiver limitation. A low residual with a bad fit points upstream or to estimation.
- **T2 · Representation.** In the separate linear unit-ball problem the exact optimum is $\max\{\|B|_{\ker A}\|,\|(I-\Pi_V)B\|,\sigma_{r+1}(B)\}$ for observation $Au$, target $Bu$, free continuous $r$-code and output span $V$ (`P/sizing.tex:15–47`). A change of basis within $V$ cannot enlarge it. Enlarging $V$ can.
- **T3 · Dual.** Ask for a separating residual $z\perp V$ with $\langle z,t\rangle\ne0$ or construct a decoder. A sampled training failure provides no such certificate. A mixture outside the attainable set can fail even for a singleton list.
- **T4 · CERTIFIED.** The minimax identities have the displayed quantifiers. Identifying one run's excess with a worst-problem mixture gap is rejected. On a finite metric image every selector is continuous, so $E_{\rm rep}=E_{\rm sel}$ there for a fixed receiver absent extensions or slope limits.

### L4 · Why can one square per target require n continuously generated rows?

Take $n\ge2$, $r\ge1$, $P=uu^\top$ on the whole unit sphere, $\alpha,t\in[0,1]$, $|t-\alpha|\le\eta$, $O=(P,t)$, $T(x)=\alpha x^\top Px$ on unit inputs and $R(D)(x)=\|Dx\|^2$, $D\in\mathbb R^{r\times n}$, $\|D\|_{\rm op}^2\le b$. Write $d=\min(\eta,1/2)$, $c=\max(d,1-b)$. Then

$$
(E_{\rm obs},E_{\rm rep},E_{\rm sel})=(d,c,\ \mathbf 1_{r<n}+c\,\mathbf 1_{r\ge n}).
$$

Gain ambiguity gives $d$. A cap and a pointwise choice of sign give $c$. For continuous $H$, $u\mapsto H(uu^\top,1)u$ is odd with values in $\mathbb R^r$. If $r<n$, Borsuk–Ulam forces a zero. At that very $u$ the requested value is 1 and the output is 0. The zero receiver attains worst error 1. For $r\ge n$, use $D=\sqrt{g(t)}P$ with zero padding, where $g$ clips the optimal gain estimate to $b$. See `P/quadratic.tex:7–61` and `M/01_foundations/B_theory/QuadraticWidth/QuadraticWidth.lean:17–62`.

- **T1 · Prototype.** Set $\eta=0,b=1$. Each individual target has rank one, yet $(0,0,1)$ occurs. The deficit is the number of continuous factor rows across a family. It is unrelated to the width ratio of two arbitrary LMs. At $\eta=0.1,b=0.6,r<n$ the triple is $(0.1,0.4,1)$, exhibiting all three costs.
- **T2 · Basis.** In the plane a half-turn returns the same line while a putative oriented factor reverses its signed response. The fiber of $u\mapsto P$ is the two-point set $\{u,-u\}$. The base is $\mathbb{RP}^{n-1}$. The one-row lift would section the antipodal cover. For multiple rows the odd-map argument supplies the stronger obstruction. Orthogonal coordinate changes preserve it. `M/01_foundations/B_theory/ClassicalGeometry/QuadraticGauge.lean:34–54`.
- **T3 · Inversion.** Return the PSD Gram matrix $gP$ directly, under the same rank cap. The attainable functions remain identical and $E_{\rm sel}=c$ for every $r\ge1$. Alternatively allow discontinuous choices, two squares in the plane, signed orientation, or a local chart. A scalar bias alone lowers the noiseless narrow floor to $1/2$. For optimally chosen continuous extra scalars on $u$ the exact unit-gain row requirement is $n$ at $m=0$, $n-m+1$ for $1\le m\le n$, then 1. The first extra scalar saves **zero** rows. Extra functions of $P$ alone cannot help. `P/quadratic.tex:94–123,150–201`.
- **T4 · CERTIFIED correction to Batch A.** Target variation on an observation fiber is an information obstruction. It is **unnecessary** for the non-section obstruction. The continuous narrow factor can fail on a fully observed target. The conjunction “non-section × rank deficit × target variation” is false as a necessary law. The two causes can coexist or vanish independently.

**A derived lemma worth trying to break.** Drop perfect antipodal symmetry. Suppose $O$ is continuous on the unit sphere, $\sup_u d(O(u),O(-u))\le\delta$, $H$ is $L_H$-Lipschitz into operator norm, $D_u=H(O(u))$, and the unit quadratic target and $r<n$ remain. The odd map $(D_u+D_{-u})u/2$ has a zero. There $\|D_u u\|\le L_H\delta/2$, so

$$
\sup_{u,x}\left|\|D_u x\|^2-(u^\top x)^2\right|\ge [1-(L_H\delta/2)^2]_+ .
$$

This paper derivation is separate from the repository's Lean results. It gives a price for a weak signed channel. With $O(u)=(P,\epsilon u)$ in the product max metric, the one-row exact bypass $H(P,s)=s^\top/\epsilon$ has $L_H\delta=2$. For $H=t s^\top/\epsilon$, $0\le t\le1$, equality holds at $1-t^2$. Removing the slope cap lets an arbitrarily weak sign signal work. A finite sweep alone cannot certify the continuum lower bound. See experiment 1 for a sharpness check.

### L5 · Which limit actually explains the scaled failures?

**SOP-25 inversion.** Imagine a perfect predictor tomorrow. Even then a fixed linear dictionary $V$ has normalized squared error at least $\|(I-\Pi_V)t\|^2/\|t\|^2$ for each nonzero target in action coordinates. Imagine a perfect receiver instead. A conflicting observed pair still imposes $\Delta/2$. These counterfactuals separate what further training could change.

| Evidence, all REPORTED | What failed or survived | What would discriminate causes |
|---|---|---|
| Two-behavior synthetic decoder and steering | Matched margin +0.3337 against +0.0141 control, later 48/48 strict steering cases. Four-behavior decoding had three 0/96 development runs. `M/research-log.md:3346,4191,5199,5262,5339`. | Hold subject diversity, sample count and architecture fixed, match nearest-retrieval and constant controls, vary only the requested target family. Two behaviors can be served by prototype lookup. |
| Four-behavior edit | V9 representation gates 278/288. V10 ridge weight edit **4/288** development, 73/288 target predictions, mean target margin relative to nearest train −0.79727. Final pool sealed. `M/research-log.md:6160,6237–6259`. | Hold target outputs fixed and compare oracle target-weight retrieval, optimal span fit, ridge, chart-conditioned and direct-output decoders. Different gate definitions preclude subtracting the two pass rates as a selection gap. |
| Dense Qwen2.5-1.5B | 19 train checkpoints, six validation lineages, five held-out capability lineages. All seven capability $R^2<0$. Raw dense train cosine +0.9999 versus validation +0.0049, permutation $p=0.1278$, error 42.59 against 1 for no edit. | Memorization and poor transfer are plausible. Use family-disjoint splits, whiten on train only, compare scale-only, metadata, random and matched dictionary controls. Stability across seeds does not imply identifiability. |
| Qwen oracle and replay | Training leave-one-lineage-out orthogonal residual **0.9395393**, hence **6.0461%** squared energy captured in this metric. Regularization added only 0.00000823. Direction normalization and calibration gave dense dev +0.01010, $p=0.13750$, error 1.0001194. Six evaluated fits failed, three refinement flags inherited ineligibility. The 640-item panel stayed sealed. | A numerical projection floor conditional on bank, metric, cutoffs and folds. Widen the span with independent atoms, compare held-out oracle residual before decoding. A tiny ridge gap argues against tuning ridge alone. The earlier FP64 parity target $10^{-10}$ also failed, so freeze actual input bytes for replay. `D/E_empirical_large_experiments/llm_weight_decoding/README.md:47–89,175–237`. |
| Text-to-LoRA and SANE | Five reconstruction media failed family transfer. Constant probes after refinement scored 0.4572 versus 0.4493. Off-family retained 99.60% of NLL improvement in the separate functional study. The released adapter did improve OpenBookQA by 20 points. SANE Constant-Code led accuracy $R^2$ at 0.4098 while reconstructed classifiers were near chance. | Separate a generic useful update from task-specific decoding. Cross adapter and family identity, normalize scale, retain constant-code and label permutations. `D/D_reproduced_medium_experiments/text_to_lora/README.md:3–9,155–161,225` and `sane/README.md:145–152`. |
| ProbeX precision | NF4 DINO transfer 0.9311→0.9310, ResNet 0.9099→0.5228. The original BN statistics remained. | Cross FP32/NF4 with frozen/recalibrated BN, equal calibration images, measure subject accuracy too. NF4 after recalibration below 0.90 rejects Batch A's proposed recovery threshold. Recovery alone would not exclude interacting errors. `probex/README.md:99–111`. |

**T1.** First replay deterministic baselines and a known realizable synthetic edit. Next increase estimator capacity with $O,R$ fixed. Finally change the receiver and measure the oracle again. These isolate implementation, estimation and representation. **T2.** Gauge-align only with training anchors. Compare action loss, function loss and raw weight loss on the same pairs. A different winner is a metric dependency. **T3.** Compare target-revealed oracle, refined observation and discontinuous retrieval. If a finite zoo lookup wins, check out-of-family performance before crediting a continuous mechanism. **T4.** The claim that scaled failures are forced by a fiber diameter or a non-section is `FALSE_BEDROCK_SUSPECT`. Require a conflicting pair at a declared tolerance, an independently bounded approximation subspace, or an embedded continuous family with the relevant lift obstruction. A negative gate supplies an upper bound on attainable performance for **that attempt** only.

### The puzzle artwork · which distinctions survive each arrow?

**Q1 · What could attract independent models?** A common positive-pair law can fix a common *subspace*. For [Balestriero–LeCun, 2610.39302](https://arxiv.org/abs/2610.39302), take a finite world with positive $p$, injective renderings, shared symmetric $\Pi$ of marginal $p$, comparable function classes, and population optima unique up to $O(k)$. In the squared-distance whitened case, diagonalize $K=D_p^{-1/2}\Pi D_p^{-1/2}$ on $\sqrt p^\perp$. With gap $\delta=\mu_k-\mu_{k+1}>0$, rows of $D_p^{-1/2}V_k$ give the solution up to a single orthogonal action, including reflections. For two kernels with common marginal and gap on the reference, optimal paired RMS discrepancy is at most $(2\sqrt2/\delta)\min(\sqrt k\|\Delta K\|_2,\|\Delta K\|_F)$. See `txt_2610.39302.txt:115–136,958–962`. A gap controls a subspace, not signs of individual eigenvectors. An unwhitened next-token factorization has $(h,w)\mapsto(Ah,A^{-\top}w)$ for $A\in GL(k)$ preserving logits. A shear can change nearest neighbors. Tied weights or architectural constraints can reduce that freedom. The paper explicitly distinguishes this reading from spectral JEPA (`txt_2610.39302.txt:195–197`).

**Q2 · Where is the erasure boundary?** [PRH, 2405.07987](https://arxiv.org/abs/2405.07987) compares Gram-induced neighbor overlap. [The Platonic Manifold](https://coherence.greenloom.org/labs/the-platonic-manifold/) fits $\arg\min_{Q^\top Q=I}\|XQ-Y\|_F$ on centered, reduced paired points. Full-rank exact spanning pairs fix $Q$. A high retrieval score does not imply the existence of a causal edit. The oscillator study reports 1,791/2,000 first choices on GPT-2 tokens. A separate shuffle sequence drops 91.6%→28.9%→0.25%. Shared vocabulary alone supports a strong sentence baseline. Eleven stronger steering comparisons failed correction, and domain-held-out steering fell to 6.2%. Require disjoint anchor/test identities, matched answer classes, lexical masking and scrambled associations. **Two identical kernels can both erase the same target bit**. Experiment 1 disproves the expectation that kernel mismatch and fiber error must rank pairs alike.

**Q3 · Where do the dual questions collide?** Forward transport asks what remains separable. Inverse selection asks whether those distinctions suffice to implement a target. For [Yang, Poggio, Chuang and Ziyin, 2510.02670](https://arxiv.org/abs/2510.02670), compare a tuple to its transposition. Equivariance and a $K$-Lipschitz update field in $x'=x+\eta U$ give

$$
(1-\eta K)\|x_i-x_j\|\le\|x'_i-x'_j\|\le(1+\eta K)\|x_i-x_j\|.
$$

Below $1/K$ this is bi-Lipschitz transport on the neuron set. Pushforward preserves mass of corresponding sets, potentially changing density relative to Euclidean volume. At equality the lower bound vanishes. Above it, merging becomes possible. For $U=-Kx$ equality collapses everything and $\eta=2/K$ gives a reflection. At that same large step, $U(x,y)=(-Kx,-Ky/2)$ collapses the second coordinate. Fixed-radius point-cloud Betti numbers can change under simple rescaling. See `p3.txt:278–352`. Neither a bound on neuron motion nor a neighbor overlap theorem gives a weight selector.

**FERN provides a controlled erasure.** At fixed evidence $x_0$ and cache, isolate the core entry $s=x_0+r_0W_hN_\epsilon(h)$, with $N_\epsilon(h)=h/\sqrt{\|h\|^2/d+\epsilon}$ and fixed anchor scale $r_0$. For $\epsilon=0,h\ne0$, $N_0/\sqrt d$ implements the positive-ray quotient onto $S^{d-1}$ and keeps antipodes distinct. For $\alpha>0$, $N_\epsilon(\alpha h)=N_{\epsilon/\alpha^2}(h)$. Positive epsilon keeps a small radial signal, large near the origin. In real arithmetic the radial norm is then strictly increasing. `fern_repo/src/fern_v5_dualbank.py:105–111,649–666` includes alternative branches, `fern_repo/src/fern_v4_2.py:58–61` the inherited entry. `fern_repo/tests/test_fern_invariants.py:46–55` checks tolerances. Scale blindness for every input, a contraction, and absence of all possible step cues remain unproved.

A second, independent equality fixes duplication. At identical keys and values let $Z_f,Z_n$ be far and near softmax masses before normalization, $S_f,S_n$ the vector sums. Two near copies each get bias $c$. Subtraction gives

$$
A_{\rm dual}-A_0=\frac{(2e^c-1)(Z_f S_n-Z_n S_f)}
{(Z_f+2e^cZ_n)(Z_f+Z_n)} .
$$

Uniform equality over nondegenerate configurations holds iff $2e^c=1$, i.e. $c=-\ln 2$. With $m$ copies use $-\ln m$. An all-near prompt or coincident conditional means cannot identify $c$. Different live states break the duplicate premise. See `fern_repo/src/fern_v5_dualbank.py:576–612`. Neither this local equality nor flat NLL establishes a global fixed point.

**Self-peel by cancellation.** Remove common positives and the JEPA guarantee disappears. Keep them but choose a target orthogonal to their selected features and perfect alignment coexists with complete failure. Keep the target and change only factor output to Gram output and the selection wall disappears. Keep all neurons homeomorphic and choose a constant probe and the observer loses everything. The useful joint question is always *which target survives this map, and which representation can implement its inverse task?* No common dynamics is assumed.

## 2. Surprise B · Four ways an apparent invariance can fail

### B1 · Muse Glimmer 1.5 and the discrete gauge equation

**T1 · Reconstruct the failure before changing the arm.** `siliglimmer_repo` at `965ad2c`, `verification/AUDIT_LOG.md:145–169`, reports all 11 FP32 arms below $10^{-4}$, combined maxima $1.7643\times10^{-5}$ and $3.0518\times10^{-5}$. All 11 BF16 arms exceeded 0.02, at 0.125–0.25. No-op gave zero. A vacuous omitted-gate control was repaired and failed at 189.9594 FP32. In the **different** Gate 10 probe, both combined floor and ceil arms gave 0.0 in BF16 and FP32 on layers 0 and 3 over 16 passages. Arbitrary-scale controls gave 0.1875 and 0.25, wrong geometry 26.25. Layer 0 changed 108/148 of 256 V channels and 12,144/7,824 of 19,968 MLP channels respectively. Nearest-power could silently select identity. See `verification/independent/gate10-floor-ceil-2026-12-20/README.md:3–15`.

**T2 · Change the representation.** With column vectors, fixed attention scores, and $D_v,D_m$ positive diagonal, let $\bar D_v$ repeat each KV scale onto its corresponding query-head output channels. Abstract the unmodified gate and token mix into $F$. On the V path $F(D_v z)=\bar D_vF(z)$, and for $\mathrm{SiLU}(Gx)\odot Ux$ the corresponding action is $D_m$ on $Ux$ alone. Thus the real action is

$$
(V,O,U,B)\mapsto(D_vV,\ O\bar D_v^{-1},\ D_m U,\ BD_m^{-1}).
$$

$B$ is the down projection. Gates stay fixed. A dense rotation generally fails to commute with a varying coordinate gate. Scaling the gate input changes its nonlinearity. Unhandled biases, KV layouts, normalization on a moved coordinate, or exposed residual taps change the map. This is no license to move Q/K through RoPE or to fold G1/U128. Compare `scripts/probe_power2_floor_ceil_gauges.py:12–31` with `verification/independent/gate10-floor-ceil-2026-12-20/gate10_advocate_check.py:135–158`.

**T3 · Invert the round trip.** Let $Q_b$ be rounding to the binary storage format with round-to-nearest, ties-to-even. BF16 has seven explicit fraction bits, hence precision eight on normals. Distinguish format from the hardware kernel ([NVIDIA format](https://docs.nvidia.com/cuda/cuda-tile-cpp-api-reference/general_principles.html), [conversion modes](https://docs.nvidia.com/cuda/cuda-math-api/cuda_math_api/group__CUDA__MATH____BFLOAT16__MISC.html)). For one producer scalar $u$, consumer scalar $v$ and $s>0$, the exact storage section for an already stored pair requires

$$
(Q_b(su),Q_b(v/s))=(su,v/s).
$$

For an arbitrary real master the stronger useful commutation test is $C_s(x)=Q_b(sx)-sQ_b(x)=0$ and $C_{1/s}(y)=0$ on the paired domain. If staging through FP32, replace each left rounding by the actual casts and multiply/divide sequence. The exact product residual **before final accumulation** is

$$
Q_b(su)Q_b(v/s)-Q_b(u)Q_b(v)
=sQ_b(u)C_{1/s}(v)+s^{-1}Q_b(v)C_s(u)+C_s(u)C_{1/s}(v).
$$

Cancellation can hide individual defects. Output parity is weaker than a section. For $s=2^j$ the neighboring representable numbers and midpoint parity shift together wherever all required exponents stay in normal range. The same relation can propagate through identically ordered, homogeneous operations if cast boundaries, accumulation and reductions respect the scaling, and matched consumer products cancel the exponent. It need not survive subnormal transitions, flush-to-zero, overflow, mixed-scale sums before cancellation, changed kernels, rounding modes or a new low-bit group quantizer.

**T4 · CERTIFIED, precisely scoped.** A uniform two-sided exact multiplier on normal binary values away from range boundaries must in particular represent $s$ and $1/s$ exactly for the unit input. Both are dyadic only when $s=2^j$. Conversely these exponent shifts work on the safe domain. At finite exponent limits there is no nontrivial global shift on every finite input. On a particular tensor other scales can work, e.g. $(u,v)=(2,3),s=3/2$. The exploratory maps choose $s=2^{\mathrm{clip}_{[-4,4]}(\lfloor\log_2 d\rfloor)}$ or the ceiling counterpart, not a group closed under arbitrary composition.

**CHECKED HERE · exact rational counterexample.** For $u=129/128,v=1,s=3/2$, BF16 ties-to-even gives $Q_b(su)=97/64$ and $Q_b(v/s)=171/256$. Product $16587/16384$ rounds to $65/64$, one BF16 step above $129/128$. At $s=2$ and $1/2$ the same pair is exact. This disproves universal continuous-gauge parity. It does not predict a particular layer's 0.25. Necessity of failure for every non-power, full-model exactness, and quantized quality gains are all rejected or `FALSE_BEDROCK_SUSPECT`. FP32 passing a tolerance is consistent with much smaller roundoff.

### B2 · A file can stay unchanged while the function moves

**T1.** `weird_silicon_repo/02-pte-tuning` at `b6f665f` stores pairs of page indices. On 4 KiB pages let $W$ be the immutable file and $W'_i=W_{\sigma(i)}$ the logical view. For disjoint swap pairs $\sigma$ is an involution. It generally changes the function. `README.md:44–52,62` reports zero modified backing-weight bytes and 22.84/18.02 KiB of adapter data. The statistic is $(L_0-L_{\rm PTE})/(L_0-L_{\rm LoRA})$, reported **99.27%/99.66% of NLL gain**. SQL exact match was 83.3% versus 91.7%, math 95.8% versus 100%. Random swaps were weak. This is an adaptation, not a gauge proof.

**T2.** A permutation is orthogonal on flattened file coordinates. Moving half-rows inside only `gate_proj` need not respect the model's channel algebra. The same loss scalar can hide different logits. **T3.** Compare the remapped view with an immutable-source gather, then undo it. `libpte_mmu.c:47–73` maps offsets in the original file, not the evolving logical array. A 2-cycle is a valid swap. Repeated destinations can overwrite, aliases need not be bijective, and acyclicity is neither necessary nor sufficient for a permutation.

**T4 · CHECKED HERE.** Decoding the two bundled `adapters/*.pte` headers and entries as little-endian `<8s6I` then `<II` gave version/mode 1/1, 4,096-byte pages, SQL 2,919 pairs/5,838 distinct endpoints, Style-Math 2,303/4,606. Both stayed within eight slots of 24,576 pages with matching layer and half-row parity. The induced permutations have $\sigma^2=I$. This certifies the lists only. Actual remapping, switch latency, task scores and hardware parity were not rerun. A checksum of the original file cannot certify a virtual view.

### B3 · Why can an unclipped ratio have controlled variance?

**T1.** At fixed history $h$, let $q$ be the logging engine, $p$ the learner, both normalized with common positive support. Let $w=p/q$, $\ell=\log w$. The [REINFORCE-K paper](https://arxiv.org/abs/2612.27713) has inconsistent KL direction labels across accounts. Use `p4.txt:276–295,316–330`, Algorithm 1 and Theorem 1. The loss is the mean over sequences of their mean $-Aw$ plus $\beta$ times the mean of $\ell^2/2$ over all unmasked tokens. Different lengths matter. For fixed integrand $f$, $\mathbb E_q[wf]=\mathbb E_p[f]$. This does not correct the distribution of histories, endogenous group baselines or the extra regularizer.

**T2.** $\mathbb E_q[\ell^2/2]$ is a local second-order surrogate. The exact divergences are $\mathbb E_q[-\ell]$ and $\mathbb E_q[w\ell]$. For $|\ell|\le c$ throughout support, $\epsilon^2=\mathbb E_q\ell^2$, $\kappa(t)=(e^t-1)/t$ with $\kappa(0)=1$,

$$
\kappa(-c)^2\epsilon^2\le {\rm Var}_q(w)=\mathbb E_q[(w-1)^2]\le\kappa(c)^2\epsilon^2.
$$

**T3.** Divide $w-1$ by $\ell$ and use monotonicity of $\int_0^1 e^{t\ell}\,dt$. Conditioning on a bin of observed ratios typically destroys $\mathbb E_q w=1$. The same inequalities then concern the second moment around **one**, not within-bin variance. Without the band, $\Pr_q(|\ell|>c)\le\epsilon^2/c^2$ still holds. For $q=(s^3,1-s^3)$ and $p=(s,1-s)$ as $s\downarrow0$, $\epsilon^2\to0$ but the first variance contribution grows like $1/s$.

**T4 · CERTIFIED.** The sandwich holds inside its support condition. “Small average log penalty guarantees stability” is false. A small observed penalty cannot rule out unseen tails. The SGQ4 substitution in section 5 changes $f$ and the estimand. No throughput or OOD conclusion follows.

### B4 · Why did Nibbling's gains separate?

**T1.** [Baseten Nibbling](https://labs.baseten.co/articles/nibbling-open-source-post-training) used Inkling 2 **Small**, domain RL teachers and on-policy multi-teacher distillation. Ten held-out environments at high effort rose 62.0→74.0 for the student with 40% fewer output tokens. On 15 OOD benchmarks the accuracy gains largely disappeared, e.g. SWE-bench Pro 60.1→59.0 with 53K→34K tokens. Different attempted tasks, graders and caps can all change the comparison. See `REPORT_BATCH_B_GLIMMER_POSTTRAIN.md:19–25`.

**T2.** Separate accuracy at fixed budget from cost at fixed quality. Report capped failures, domain-level uncertainty and length distributions. **T3.** For unchanged per-domain conditional improvements $g_d$, the mixture effect is $\sum_d(P_{\rm out}-P_{\rm in})(d)g_d$. Reverse the mixture or reweight to common support. New domains may have no overlap, and changed conditionals need a separate term. See whether a length-matched baseline erases the advantage. **T4.** No distribution-free transport of a positive mean is possible without further constraints, as $g=(1,-1)$ and opposite point masses show. The cause of this particular erasure is `FALSE_BEDROCK_SUSPECT`. Nibbling used its own teacher corrections. It is not a REINFORCE-K replication.

**Recursive stop.** The four equalities concern stored numbers, file bytes, conditional expectations and task mixtures. Holding one fixed leaves the next unconstrained. The exact bridge between the first and third is measurable only after both paths produce distributions on the **same** tokens and histories. Compare $w$ then. No common gauge group connects all four.


---

## 3 · Surprise C — Externalized-Substrate Verification & Spec-Completeness Wall

### C1 · Why can a verified checker still miss the point?

**T1 · Separate the contracts.** In `who-specs-the-provers`, fix an environment, term and type in the supported language. Write $S(j)$ for derivability of that judgment and $C(j)$ for checker acceptance. Rocq4All targets $S(j)\leftrightarrow C(j)$. Soundness alone gives $C\Rightarrow S$. Even a checker that rejects every input satisfies it. A consistency-only result such as the one discussed for `con-leche` asks still less about individual judgments. See [the Galilei snapshot](raw/galilei.txt).

**T2 · Change representation.** Follow a contract through `anthropics/rattle`. AnTT pre/postconditions become obligations on MIR. The verified x86 backend preserves MIR semantics under its machine model. Source → MIR remains trusted (`raw/anthropics_rattle.txt:29–43`). In `riverai-org/godel`, separate the proof carried by a GPU kernel from the post-lowering audit. The **42 ms** counterexample oracle example is a clamp with $x=1,\ lo=hi=0$, one refuted postcondition in a three-obligation run. PR **#2** concerns x86_64 constant-time **false positives**. Neither datum measures GPU proof latency. See `raw/riverai-org_godel.txt:43–53,173,331`.

**T3 · Invert the arrow.** Delete one known valid judgment from the accepted set. Soundness survives, completeness fails. Now delete it from *both* sets. The biconditional survives, agreement with the original intent fails. Independently preserve the expected judgment as a regression witness. Gödel II concerns a sufficiently strong consistent effective theory proving its own consistency under standard hypotheses. A proof that an implementation decides a specified relation has a different conclusion.

**T4 · CERTIFIED.** If $I$ is the intended set, checker correctness closes $C\triangle S$. It leaves $S\triangle I$ unconstrained. A witness from either side of that second symmetric difference defeats the end-to-end claim. “Zero global axioms” alone supplies no witness of coverage.

### C2 · Why does more accessible state sometimes help?

**T1.** `Cranot/roam-code` indexes parsed code in a local SQLite graph. Callers and impact sets can select tests. `letta/swarm-harness` gives fresh-context workers shared memory. In Letta's six-hour search the mixed four-worker swarm found **+11.5%** vLLM decoding speedup over the reference recipe, the single agent **+3.7%**, homogeneous swarms **+7.7% / +7.9%**. Same elapsed time leaves total inference spend and search breadth free. See [Roam](raw/Cranot_roam-code.txt) and [Letta](raw/letta.txt).

**T2.** `open-edith` exposes a zero-output-token gate. A backend can still score a token. Fit $\hat p=\sigma(az+b)$ on labeled traces, freeze the threshold, then measure false accepts and false rejects on a disjoint replay. Retain rejected traces too. Calibration on the accepted subset cannot recover the missing denominator (`raw/jaycewalzer1_open-edith.txt:8–24,38–41`).

**T3.** Hold the candidate line `theorem t : True := trivial` fixed. Put it once at top level and once inside `/- … -/`. A line-only predicate receives identical input for opposite labels. Both `1337isnot1337/cops` paths reported the commented declaration. The recovery sample also missed 9/10 declaration forms. Python/C parity can preserve the same error. Supply lexical state including nested comment depth, then compare with labeled spans. See [recovery](RECEIPT_COPS_RECOVERY.md) and [reproduction](RECEIPT_STAGE_COPS_PR.md).

**T4 · CERTIFIED collision.** For any observer $O$, $O(x)=O(y)$ and $I(x)\ne I(y)$ preclude a perfect $g\circ O$. This is the same fiber test as Section 1. Whether graph retrieval, calibration or diverse workers *repair* a given collision remains `FALSE_BEDROCK_SUSPECT`. Replay identical tasks with fixed total tokens, tool calls and grader, then ablate shared state and model diversity separately.

---

## 4 · Surprise D — Triple Looped-Transformer & Scale-Gauge Convergence

### D1 · Which part of a loop actually forgets scale?

**T1.** Fix the prompt, positions, initial state $x_0$ and frozen bank. In FERN's `reset_wh` path let $r(h)=\|h\|_2/\sqrt d$. In the ideal nonzero regime,

$$
s_t=x_0+\|x_0\|_{\mathrm{rms}} W_h\,\mathrm{RMSNorm}(h_t),\qquad
\mathrm{RMSNorm}(h)=\sqrt d\,h/\|h\|_2.
$$

**T2.** $\pi(h)=h/\|h\|_2$ identifies $(\mathbb R^d\setminus\{0\})/\mathbb R_{>0}$ with $S^{d-1}$. Thus $s(\alpha h)=s(h)$ for $\alpha>0$. A sign flip changes the direction. A singular $W_h$ can collapse still more directions. In `fern_repo/src/fern_v5_dualbank.py:105–111,747–779` the actual normalizer gives $N_\epsilon(\alpha h)=h/\sqrt{r(h)^2+\epsilon/\alpha^2}$ with $\epsilon=10^{-6}$. The near-origin exception exists even in exact real arithmetic.

**T3 · Count mass before softmax.** Replace a key of logit $z$ by two identical copies with the same value and common bias $c$. Preserving its unnormalized mass requires $2e^{z+c}=e^z$, hence $2e^c=1\iff c=-\ln 2$. With a positive unduplicated competitor this also restores the original aggregate probability. Duplicating *every* key makes a common bias invisible after normalization. Once live keys or values move, the prior correction cannot restore their old content.

**T4 · CERTIFIED.** Positive-ray descent and duplicate-mass conservation are independent identities. Neither implies angular contraction, monotone confidence or a long-context gain. The reported ALiBi versus bare RoPE comparison changes positional encoding (PE). EXP-ML205-04 holds it fixed.

### D2 · What do the other loop sightings add?

**T1.** `Inkling-2-Mini-Base` is a 26.4B looped MoE. The cached Base configuration has `core_start=6`, `core_end=18`, `num_passes=3` and `gate_rank=64`. The earlier [Base versus post-trained diff](../../stage1_inkling2_tomography/FINDINGS.md) sampled **324/1244** tensors. Median relative controller movement exceeded router movement, while the attention comparison was mixed. Cheaply observing a family can bias its apparent importance.

**T2.** `deepfates/inky` exposes loop-pass introspection. Compare $p_T(\cdot\mid x)$ for $T=1,2,3,4$ on one fixed prefix. Separate depth runs require a trace check before treating them as intermediate logits of one execution (`raw/deepfates_inky.txt:19,36,180`). `alesha-pro/maya-inkling-mini` supplies a different test, whether expert placement and CPU fallback preserve the same decode. Pin weights, format, tokens and depth before comparing KV hashes or logits. See [P242b, section 2.2](../../PORTALS_P242_SILICON_MOE.md).

**T3.** Write $h_{t+1}=F_\theta(h_t,x,K_t,t)$ with shared core parameters. Vary $T$ while holding runtime fixed. Then vary runtime at fixed $T$. A pass-dependent controller, a changed cache and an extra application of a shared block are three separable perturbations. Only a radial intervention tests descent.

**T4 · Stop.** The shared observation is repeated use of a core. Inky and Maya expose or execute Inkling, so counting them as independent architecture replications would double-count evidence. Importing FERN's gauge into Inkling or treating a tensor delta as a causal mechanism is `FALSE_BEDROCK_SUSPECT`. The local header check paired **1244/1244 names, shapes, dtypes and extents**. Payload coverage in the earlier study remains **324/1244**.

---

## 5 · Strict Law-5 Exact-Operator Math↔ML Convergence Matrix

**Admission rule.** Name the objects, map and equality. `EXACT_MAP` covers only the displayed operation. `STRUCTURAL_OBSTRUCTION` requires a failed hypothesis or counterexample. `NO_MAP` means the proposed bridge lacks the requisite typed data. A diagnostic constructed here carries no claim about what a training run optimized.

| Bare form | LPI-205 substitution and decisive check | Verdict |
|---|---|---|
| **1 · `math0` quotient / section** | For $q:X\to q(X)$, $f=\bar f\circ q$ iff $f$ is constant on fibers. Set $q(u)=uu^\top$ on the unit sphere. In `muat`, $x^\top q(u)x$ descends. A continuous one-row factor would also have to choose a sign continuously. In C2, the same descent criterion fails on the comment pair. | `EXACT_MAP` |
| **2 · NeDO / Caelis three-vector Gram determinant** | Take three unit representation rows $U$ in a JEPA common orthogonal frame. For $G=UU^\top$ and off-diagonals $a,b,c$, $\det G=1+2abc-a^2-b^2-c^2$. Substituting $UQ$ with $QQ^\top=I$ fixes $G$ entrywise. In dimension three this is squared volume. | `EXACT_MAP` |
| **3 · `continuum` Schur complement** | Flatten the PTE update $d$ and a fixed LoRA direction $l\ne0$ in one positive metric. For their Gram matrix $\left(\begin{smallmatrix}A&B\\B&C\end{smallmatrix}\right)$, eliminating the scalar coefficient gives $\min_z\|d-zl\|^2=A-B^2/C$. EXP-ML205-06 measures the complementary energy $B^2/(AC)$ for $A>0$. | `EXACT_MAP` |
| `math0` section obstruction | On the equator of the projective example a lifted half-turn ends at $-u$ over the same projector. Identifying endpoints defeats continuous rank-one selection. Two rows $H=P$ give $H^\top H=P$. This restriction is stronger than descent of the target. | `STRUCTURAL_OBSTRUCTION` |
| CAT(0) midpoint inequality | $d(z,m)^2\le[d(z,x)^2+d(z,y)^2]/2-d(x,y)^2/4$ forces unique midpoints. Antipodes on FERN's ideal round sphere for $d\ge2$ admit distinct geodesic midpoints. Chordal distance lacks a spherical midpoint there. Neither metric licenses global CAT(0) contraction. | `STRUCTURAL_OBSTRUCTION` |
| `HasFullNorm` nested-profile Gram slice | On **one** Inky prefix chain use incidence vectors $v_i(k)=\sqrt{\delta_k}\,\mathbf1_{k\le i}$ of shared cache positions. Then $\langle v_i,v_j\rangle=\sum_{k\le\min(i,j)}\delta_k$, exactly the nested clock kernel $G_{ij}=t_{\min(i,j)}$ with $t_0=0$. Across forks use the last common ancestor. No statement about dot products of learned keys. | `EXACT_MAP` |
| `HasFullNorm` → RMSNorm | A scalar RMS gives no digit-profile lift or nested overlap identity. Equal norms permit opposite inner products. | `NO_MAP` |
| Strassen duality → `muat` mixtures or swarm scaling | Catalytic domination $x^n c\preceq y^n c$ implies $\phi(x)\le\phi(y)$ for monotone semiring characters with $\phi(c)>0$. Neither averaging errors nor adding workers supplies a compatible product, preorder and catalyst. The finite-profile converse cannot be imported. | `NO_MAP` |
| SiliQuant PC-WSC $H_a=H+aI$ | For activation covariance $H=XX^\top/N$ and weight error $D$, $\mathrm{tr}(DH_aD^\top)=\|DX\|_F^2/N+a\|D\|_F^2$. Apply this same right metric to both adapter directions in 06. The synthetic $H$ there is specified in advance. | `EXACT_MAP` |
| PC-WSC shift → BF16 symmetry | For invertible diagonal $S$, transforming $D\mapsto DS$ and $H\mapsto S^{-1}HS^{-\top}$ preserves the first term. Adding $aI$ again changes the ridge to $a\|DS\|_F^2$. Even $S=2I$ quadruples it. | `STRUCTURAL_OBSTRUCTION` |
| NeDO $SO(3)$ orientation → Gram-only introspection | For $U=I_3$ and $Q=\mathrm{diag}(-1,1,1)$ the Gram determinant stays one and $\det(UQ)$ changes sign. The invariant cannot certify handedness, whole-network equivariance or arbitrary $GL(k)$ alignment. | `STRUCTURAL_OBSTRUCTION` |
| SGQ4 × REINFORCE-K | Freeze a reward panel. Let $A=r_i-\bar r$ and $A_{\rm safe}=\min(0,A)$ for $r_i\le0$, otherwise $A$. On common support $\mathbb E_q[w A_{\rm safe}]=\mathbb E_p[A_{\rm safe}]$. Replacing the right side by $\mathbb E_p[A]$ fails whenever a positive advantage is removed on positive mass. | `EXACT_MAP` |

**Source boundary.** The local anchors are [QuadraticWidth](muat_repo/01_foundations/B_theory/QuadraticWidth/README.md), [the curvature and SGQ4 ledger](../../../cartography/CONVERGENCE_WEAVES.md) (`CONV-C108-02`, `C109-02`, `C9-01`), [the finite Strassen study](../../../../math0/studies/strassen-positivstellensatz-converse/README.md), [NeDO's equivariance audit](../../../verification/reports/PORTAL_NEDO_ERIKSSON_DELTA_DEC06.md), [the Caelis determinant](../../../studies/caelis-v1/PREREGISTRATION.md) and [PC-WSC](../../lpi186_holospheric_recursion/HOLOSPHERIC_MATH_CORPUS_DEC20.md). The Gram transfer uses the repaired invariant. The audit found broken equivariance in NeDO itself.

**Recursive stop.** A fiber collision rules out a reader. A Gram invariant rules out a distinction. A Schur residual quantifies what one chosen direction cannot explain. None ranks downstream models.

---

## 6 · Top 6 Zero-Cloud Stage-1 Experiments

**Local target.** Run from this directory with `~/.venvs/aletheia-gpu/bin/python -B ml205_stage1.py 01`, substituting the two-digit ID. [Runner](ml205_stage1.py) SHA-256 `162612c96253b3e49fd605b272dc1c598046188260998b25364fcf8275ef9519`. Seed 205, one Torch CPU thread, no network, training or writes to checkpoints. Record stdout JSON and elapsed time. A false gate kills the stated claim at this stage. A missing input, exception or nonfinite measurement invalidates the run. Costs below are budgets. Thresholds are proposed screening rules, not confidence intervals.

### EXP-ML205-01 · `siliglimmer` — does BF16 preserve the paired gauge?

**Hypothesis / target 01 · CPU <30s.** For positive BF16 factors with normal intermediates and round-to-nearest-even $R$, measure $e(d)=\lvert R(dx)R(y/d)/(xy)-1\rvert$ in FP64. Test 65,536 pairs with significands $m/128$, $128\le m\le255$, exponents $-4,\ldots,4$. For $d=2^k$, $k=-3,\ldots,3$, the exponent shift predicts zero error. This isolates one channel of the value/output or up/down compensation.

**Matched null.** Reuse each pair and exponent with $d'=2^{k+u}$, $u$ uniform on $[-1/2,1/2)$. Repeat the off-grid arm in FP32 to detect a faulty inverse.

**Kill.** Any nonzero dyadic error, fewer than 25% of off-grid BF16 pairs above $10^{-3}$, or max off-grid FP32 error above $2\times10^{-7}$. Passing leaves Glimmer's full Gate A and end-to-end logits open.

### EXP-ML205-02 · Inkling-2-Mini — full tensor diff and Model Specializer router

**Hypothesis / target 02 · one streamed pass, 8 GiB 3080.** Compare Base `b733a3f3` with post-trained `c9d02830`, main safetensors only. Pair **1244/1244** tensors by name, shape and dtype. Count unequal bytes per tensor in 16 MiB chunks, including codes and scales separately. For BF16 weights set $r(W)=\|W_I-W_B\|_F/\|W_B\|_F$. In each layer $j=6,\ldots,17$, form $g_j=\operatorname{median}_{12\ \mathrm{controllers}}r-r(\mathrm{mlp.gate.weight})$. Predict $\bar g\ge0.10$. Packed bytes alone have no dequantized magnitude interpretation. Both files together require 39,052,038,336 bytes of local reads. `--cpu` or absent CUDA uses the same one-pass algorithm with disk-dependent time.

**Matched null.** Hold layers and absolute gaps fixed. Enumerate all $2^{12}$ sign assignments and count the fraction with mean at least the observed mean. This is a diagnostic under sign exchangeability. Earlier sampling informed the contrast, so this is a census follow-up, not an independent discovery sample.

**Kill / route.** Stop on any unmatched tensor or incomplete read. Kill the controller priority if $\bar g<0.10$ or one-sided $p>0.05$. A local Model Specializer-style rule defaults to prompt-only. Permit an **SFT candidate** only on a pass plus `--audit-pass` after independent review of provenance, disjoint example IDs and a frozen held-out metric. An auditor veto keeps prompt-only. No training follows automatically. Never infer placement of Glimmer edits from Inkling deltas. Require 01 separately before considering a BF16 port.

### EXP-ML205-03 · `muat` — which section fails at one row?

**Hypothesis / target 03 · CPU <30s, exact $\mathbb Q$.** At gain and cap one, $P=uu^\top$ and $H^\top H=P$. Use the cyclic projective directions $(1,0),(3/5,4/5),(0,1),(-3/5,4/5)$. Enumerate all 16 one-row lifts $H_i=\pm u_i^\top$. Predict no lift with every squared operator jump $\|H_i-H_{i+1}\|_{\rm op}^2\le1$ including the closing edge. The nearest sign choices around the cycle multiply to $-1$.

**Matched null.** Same projectors, two rows $H_i=P_i$, or one row on the signed double cover. Separately hide gains 0 and 1 at the same panel and test $x=u$. Their scalar minimax center is $1/2$ even with unlimited rows.

**Kill.** Any feasible one-row cycle, either repair exceeding one, or fiber radius different from $1/2$. A finite set alone admits arbitrary sections. This checks the edge constraint. The continuous lower bound uses the odd map $u\mapsto H(uu^\top)u$ in QuadraticWidth.

### EXP-ML205-04 · FERN — does depth amplify radial leakage at fixed PE?

**Hypothesis / target 04 · CPU <30s.** Use `_make_tiny_fern` in `fern_repo/tests/test_fern_invariants.py`, its fixed initialization seed 0, eval mode, two 16-token sequences, `hybrid_damped_rope` throughout. Build the initial bank once. Along the unperturbed trajectory at $t=1,2,4,8$, log RMS and measure $D_t(\alpha)=\|F(\alpha h_t)-F(h_t)\|_F/\|F(h_t)\|_F$ for $\alpha=1/2,2,10$. Expect uniformly small one-step sensitivity at ordinary radii.

**Matched null.** Replay identical weights, tokens, PE, positions and bank at $\alpha=1$. Flip to $-h_t$ at identical norm to check directional sensitivity. Use $10^{-5}h_t$ to expose the epsilon floor.

**Kill.** Any ordinary $D_t>10^{-4}$ or either sensitivity control below $10^{-3}$ at any depth. This untrained intervention tests the recurrence. It supplies no loss comparison across PE schemes.

### EXP-ML205-05 · REINFORCE-K — can a vanishing log moment hide a diverging variance?

**Hypothesis / target 05 · CPU <30s, exact $\mathbb Q$ bounds.** For $s=2^{-k}$, $k=4,\ldots,12$, use Bernoulli masses $q_1=s^3$, $p_1=s$. Compute $V=(p_1-q_1)^2/[q_1(1-q_1)]$ exactly. Bound $\epsilon^2=\mathbb E_q\log^2 w$ by

$$
U=q_1(3k/2)^2+(1-q_1)\left[(s-q_1)/(1-s)\right]^2
$$

using $\ln2<3/4$ and $\ln(1+x)\le x$. Predict $sV\ge9/10$ and $U\le4s^2$ throughout. The rational certificate needs no rounded logarithms.

**Matched null.** Keep $q$ and the support fixed, take $p_1=2q_1$. Now $1/2\le w\le2$. Check $V_0\le2q_1$ exactly and the B3 sandwich at $c=\ln2$ numerically on the whole law.

**Kill.** One failed rational inequality, numerical $\epsilon^2>U$, or a single in-band sandwich violation stops promotion. Never compute the variance on a selected subset of tokens.

### EXP-ML205-06 · `weird-silicon` — can legal swaps track a rank-one LoRA direction?

**Hypothesis / target 06 · CPU <30s.** For each bundled adapter validate all disjoint endpoints, then take the first eight swaps in slot zero with even page parity. They generate $(\mathbb Z/2)^8$. Test its 70 elements of swap count four. On 32 synthetic panels per adapter let $W=R_{\rm BF16}(av^\top+E)$ have 16 rows of 2,048 entries, $L=bv^\top$ and independent standard normal $a,b,v,E$. Only $v$ is shared. For $D_\sigma=P_\sigma W-W$ score

$$
\rho^2=\frac{\langle D_\sigma,L\rangle_{H_a}^2}{\|D_\sigma\|_{H_a}^2\|L\|_{H_a}^2},\qquad
\langle A,B\rangle_{H_a}=\mathrm{tr}(AH_aB^\top),\quad H_a=\mathrm{diag}(1,2,1,2,\ldots)+0.15I.
$$

**Matched null.** Select the maximum projection on the first 1,024 columns, freeze that swap set, then score on the other 1,024. Subtract the held-out median over all 70 equal-budget choices on the same panel. This measures overlap with one fixed rank-one direction. Optimizing both singular vectors would ask a different question.

**Kill.** Any invalid permutation or failed involution stops the run. Kill if **either** list has median held-out $\rho^2<0.10$ or median paired lift $<0.05$. The panel tests the subgroup on planted structure. Real model weights, fitted LoRA factors and NLL are outside this test.

**Execution boundary · 20 Dec 2026.** Header and artificial `02` reader/router checks passed. Deterministic `03` returned squared jumps $16/5,16/25,4/5$ and radius $1/2$. All nine `05` cases passed. Alternate-seed 177 smoke runs passed `01` and `04` and **missed `06`**. Retain the negative pilot and the stated cutoffs. The seed-205 stochastic runs and full checkpoint payload diff remain prospective. No paid compute.
