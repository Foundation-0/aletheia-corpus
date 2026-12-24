# RMSNorm as a Tikhonov Resolvent: Tangential–Kronecker 2-Bit Clipping and Geometric Bounds Beyond Value-Brake Diagnostics

**Ahraz Arifuddin** · Moissanite Labs · December 2026

## Abstract

Two earlier studies of the same 1.5B checkpoints — one deriving spectral Tikhonov resolvent bounds for continual adaptation, one showing that a live final-layer Value brake fails to predict bit allocation — turn out to be two slices of a single exact operator. The Jacobian of the final RMSNorm readout is a rank-1 Woodbury–Tikhonov resolvent, $J_x = \rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, whose radial eigenvalue $\varepsilon/\rho^3$ annihilates radial error as $\varepsilon \to 0$ while the softmax–Fisher curvature on the tangent space does not cancel: it is a congruence of the spherical projector with Hellinger isometry factor $4$, curvature $1/4$, and Sylvester inertia $(V-1, 0, 1)$. We verify $345$ exact zero-float rational identities behind these claims, then test them live on Qwen2.5-1.5B Base and Instruct. Matched-norm radial perturbations produce held-out KL ratios at the float64 noise floor ($9.22\times10^{-15}$ and $-1.85\times10^{-14}$, against a $0.1$ kill gate), the actual 2-bit down-projection error is $99.75\%$/$99.78\%$ tangential, and a coupled tangential–Kronecker clipping rule cuts held-out 2-bit KL to $0.116443$ (Base) and $0.118210$ (Instruct) — $5.58\%$/$5.71\%$ below the best diagonal proxy and $5.30\times$/$5.38\times$ below round-to-nearest — while recovering exact FP32 arithmetic ($140/142$ and $141/142$) at 2 bits with zero custom loader. Two naive explanations fail under exact testing: the diagonal input-covariance proxy strictly reverses the true Kronecker risk ranking, and per-block weight MSE does not explain the KL collapse. We map the same operator boundary onto training speedruns and state the obstructions honestly.

## 1. Introduction

Paper 1 asked what continual adaptation does to a network when updates are filtered spectrally, and derived Tikhonov–Woodbury resolvent bounds for that filtering [arifuddin2026sleep]. Paper 2 asked whether a live activation intervention — restoring the final-layer Value pathway — predicts how precision should be allocated at low bit width, and answered no: uniform allocation won on held-out prose KL, the proposed protection schedule lost to its own inverse, and the best 2-bit down-projection objective differed by checkpoint [arifuddin2026value]. Each paper, read alone, describes a different corner of the same object. The final RMSNorm Jacobian appears in the first as a spectral filter and in the second as the metric that turns a weight error into a logit error. Once we wrote both down, the identity was not a discovery so much as an oversight: $J_x = \rho^{-1}I - xx^\top/(d\rho^3)$ is exactly the Sherman–Morrison resolvent $\rho^{-1}(I + xx^\top/(d\varepsilon))^{-1}$, and the "spherical geometry" that both papers invoked is either cancelled by that resolvent (the radial direction, up to $\varepsilon$) or preserved isometrically (the Fisher–Hellinger sphere, with its factor of $4$). The useful question is therefore not whether a geometric story is right, but which part of the geometry cancels and which part survives — and that question has exact answers, plus live measurements that agree with them.

The naive explanations we set out to kill are three. Per-block weight MSE should explain why clipping helps, because clipping is usually justified as reducing weight error. Diagonal input covariance should be an adequate proxy for the activation second moment, because it is separable and cheap. And blanket "spherical geometry" should explain why radial and tangential errors differ, because the readout normalises its input. All three break under exact testing. The diagonal proxy strictly reverses the true risk ranking on an explicit witness, and on the live model the full-covariance input-only objective is *worse* than the diagonal one. Weight MSE does not track the measured KL collapse; the tangential Fisher–RMSNorm risk does, with correlation $0.998$ across the clipping sweep. And the sphere cancels in one place and survives in another, with the cancellation law given exactly by the resolvent spectrum.

Our contributions are: (i) the exact operator unification of the two earlier papers, with $345$ zero-float rational checks; (ii) the radial-versus-tangential cancellation law, confirmed live at the float64 noise floor; (iii) the coupled tangential–Kronecker clipping rule, which beats every input-only objective and three matched nulls on both checkpoints while restoring exact FP32 arithmetic at 2 bits; and (iv) an honest map of what transfers to training speedruns and what does not.

## 2. Exact operator unification and cancellation laws

All exact statements below were verified in exact rational arithmetic — integers and fractions only, zero floats — across $345$ checks, byte-identical across three interpreter modes. We separate exact statements from measured contrasts throughout.

**Theorem 1 (RMSNorm Jacobian as a rank-1 Woodbury–Tikhonov resolvent).** On $\mathbb R^d$ with $\varepsilon > 0$, let $\rho(x) = (\varepsilon + \|x\|^2/d)^{1/2}$ and $R(x) = x/\rho(x)$ the radial quotient. Then the Jacobian $J_x = dR(x)$ satisfies, exactly for all $x$ and all $\varepsilon > 0$,

$$J_x = \rho^{-1}\left(I + \frac{xx^\top}{d\varepsilon}\right)^{-1} = \rho^{-1}I - \frac{xx^\top}{d\rho^3},$$

with spectrum $\{1/\rho \text{ (multiplicity } d-1),\ \varepsilon/\rho^3 \text{ (multiplicity } 1)\}$ along $u = x/\rho$, and $\det J_x = \varepsilon/\rho^{d+2}$. As $\varepsilon \to 0$, $J_x \to \|x\|^{-1}(I - xx^\top/\|x\|^2)$, the exact orthogonal projector onto $x^\perp$ with kernel $\operatorname{span}\{x\}$. Consequently a perturbation of the pre-normalisation stream along $x$ has relative sensitivity $\varepsilon/\rho^2$ against a tangential perturbation of the same norm, and its induced KL is suppressed by the square, $(\varepsilon/\rho^2)^2$.

*Proof.* Sherman–Morrison at $u = v = x/\sqrt{d\varepsilon}$ gives $(I + xx^\top/(d\varepsilon))^{-1} = I - xx^\top/(d\varepsilon + \|x\|^2) = I - xx^\top/(d\rho^2)$, and multiplying by $\rho^{-1}$ gives the second form. The spectrum follows because $J_x$ acts as $\rho^{-1}$ on $x^\perp$ and as $\rho^{-1}(1 - \|x\|^2/(d\rho^2)) = \varepsilon/\rho^3$ along $x$; the determinant is the product. At $\varepsilon = 0$ the projector is idempotent with the stated kernel. The sensitivity ratio is the ratio of the two eigenvalues, and KL is quadratic in the perturbation to leading order. □

For the real final RMSNorm ($\varepsilon = 10^{-6}$) the radial direction is not annihilated — its relative sensitivity is $\varepsilon/\rho^2 \approx 10^{-8}$ on our calibration states — but it is suppressed by seven to eight orders of magnitude. This is the quantitative content of "radial errors are almost free", and it is the operator behind the logit-norm-shrinkage diagnostics of Paper 2: shrinking $\|h\|$ is a radial move whose first-order readout effect is suppressed by $\varepsilon/\rho^2$.

**Theorem 2 (Softmax–Fisher congruence; the Hellinger sphere does not cancel).** Let $p \in \Delta^{V-1}$, $F_p = \operatorname{diag}(p) - pp^\top$ the softmax Fisher matrix, and $u = \sqrt p \in S^{V-1}$. Then exactly

$$F_p = \operatorname{diag}(u)\,(I - uu^\top)\,\operatorname{diag}(u), \qquad \operatorname{In}(F_p) = (V-1, 0, 1),$$

$F_p\mathbf 1 = 0$, and the map $p \mapsto \sqrt p$ is a $4\times$ isometry from the Fisher–Rao metric on the simplex to the Euclidean metric on the radius-2 sphere: $4\sum_i (du_i)^2 = \sum_i (dp_i)^2/p_i$ whenever $u^\top du = 0$. The Fisher simplex therefore has constant curvature $1/4$.

*Proof.* Substitute $p_i = u_i^2$; the congruence is immediate, and Sylvester's law gives the inertia from that of $I - uu^\top$. The isometry expands $\|du\|^2$ with $u^\top du = 0$. □

The contrast with Theorem 1 is the point. De-squaring ($x \mapsto x^2$) does not remove the sphere here; it maps it isometrically onto the Fisher simplex with metric factor exactly $4$. Irreducible residue after any cancellation attempt: the factor $4$ and the quadratic variance form $F_p$ itself. Where the RMSNorm resolvent cancels the radial direction, the Fisher geometry preserves its curvature — which is why Hellinger curvature does not cancel when radial projection does.

**Proposition 3 (Exact $2^{-2b}$ bit-exchange criterion).** Consider two blocks of $N$ weights each at a fixed code budget, with errors of mean zero, uncorrelated across blocks, and $\mathbb E[e_ie_i^\top] = C_i 2^{-2b_i} I_N$. Under a fixed local quadratic loss with positive semidefinite Hessian $H$, let $S_i = C_i\operatorname{tr}(H_{ii})/2$. Moving from $(b,b)$ to $(b+1,b-1)$ improves expected loss exactly when $S_1 > 4S_2$; for $S_1 = S_2 > 0$ the loss ratio is $17/8$.

*Proof.* The expected quadratic change is $S_1 2^{-2b_1} + S_2 2^{-2b_2}$; factoring out $2^{-2b}$ gives $\tfrac34(4S_2 - S_1)$, and strict convexity of $b \mapsto 2^{-2b}$ gives the equal-budget minimum at uniform allocation. □

Measured on both checkpoints of Paper 2, the isolated 2-bit KLs imply $S_G < S_V < 4S_G$, which predicts the ordering G3_V3 $<$ G2_V4 $<$ G4_V2; the measured prose KLs are $0.045284 < 0.174501 < 0.233961$ (Base) and $0.047536 < 0.141395 < 0.209909$ (Instruct) — all six predictions correct. One honest boundary: the observed $4.87\times$/$5.07\times$ KL reductions from extended-grid clipping exceed the barrier constant $4$, and that is a numerical coincidence, not a derivable threshold — the barrier compares two allocations under one loss, not two quantizers.

**Proposition 4 (Two exact obstructions).** (a) *The diagonal input-covariance proxy strictly reverses the true Kronecker risk ranking.* The exact risk of a down-projection error is $\operatorname{tr}(\Delta W^\top G\,\Delta W\,\Sigma_a)$ with $G = \Gamma E^\top E\Gamma$ and $\Sigma_a = \mathbb E[aa^\top]$; the implemented per-block objectives replace $\Sigma_a$ by its diagonal. On the exact witness $\Delta W_1 = \left(\begin{smallmatrix}-2&-2\\-2&-2\\-2&-1\end{smallmatrix}\right)$ (proxy $232$, full form $400$) and $\Delta W_2 = \left(\begin{smallmatrix}-2&-2\\-2&-2\\1&-2\end{smallmatrix}\right)$ (proxy $288$, full form $376$), the proxy ranks $\Delta W_1 < \Delta W_2$ while the true risk ranks $\Delta W_1 > \Delta W_2$. The separability assumption is not merely lossy; it is order-changing. (b) *Per-block weight MSE does not explain the KL collapse.* The MSE-optimal clipping is strictly interior and tail-dependent (on one exact heavy-tailed block, $\alpha^\ast = 3/4$ with MSE $985/21168$ against $731/10584$ at $\alpha = 1$), while the downstream metric $J_x^\top A^\top F_p A J_x$ couples blocks through the vocabulary-wide $F_p$. The measured $4.87\times$/$5.07\times$ KL reductions are measurements, not predictions of any per-block MSE law. Relatedly, the perplexity/KL inversion (3-bit variants below FP32 perplexity with positive KL) follows the exact identity $-\log q_y + \log p_y = D_{\mathrm{KL}}(p\Vert q) + p^\top\delta - \delta_y$: the sample label and the teacher expectation differ, and no better output distribution is implied.

## 3. Live empirical validation on Qwen2.5-1.5B

### 3.1 Experimental design

Both checkpoints — Qwen2.5-1.5B Base (B) and Qwen2.5-1.5B-Instruct (I), 28 layers, hidden width 1536, final RMSNorm $\varepsilon = 10^{-6}$ [qwen25family2024] — are evaluated on CPU with stored weights, eager attention and deterministic algorithms. The prose panel is 12 held-out authored passages (766 adjacent next-token pairs); calibration uses four disjoint passages with about 170 valid tokens (calibration means: $\rho^2 = 86.78$ (B) and $57.49$ (I), $\varepsilon/\rho^2 = 1.86\times10^{-8}$ and $2.24\times10^{-8}$). All calibration statistics — activation second moments, Fisher row weights, RMS norms — are computed on the calibration split only; every reported KL, NLL and arithmetic count is held-out. The arithmetic panel is the same 142-prompt suite as Paper 2 (71 ADD/SUB pairs in digit and word formats). The quantizer is the affine 2-bit clipping quantizer of Paper 2, applied only to the final down projection: 70 contiguous 128-column blocks across all 1536 rows, one clipping parameter $\alpha$ per block on the grid $0.35$ to $1.00$ in steps of $0.05$. Evaluation is exact FP32/FP64 on CPU; we make no GPU throughput or packed-memory claim anywhere.

### 3.2 Experiment 1: matched-norm radial versus tangential perturbations

We perturb the final pre-RMSNorm stream $x$ along $\operatorname{span}\{x\}$ (radial) and along a random orthogonal direction (tangential) at matched $\ell_2$ norm, over $96$ positions $\times$ $3$ perturbation scales $\times$ $3$ seeds — $864$ KL ratios per checkpoint, computed with a float64 manual RMSNorm (the shipped module upcasts to FP32; agreement checked). Theorem 1 predicts a median ratio near $(\varepsilon/\rho^2)^2 \approx 3.01\times10^{-16}$ (B) and $3.83\times10^{-16}$ (I). The preregistered kill gate was a median ratio above $1/10$.

| Checkpoint | Median KL radial/tangential | Linearised prediction | Kill gate | Verdict |
|---|---:|---:|---:|---|
| B | $9.22\times10^{-15}$ | $3.01\times10^{-16}$ | $0.1$ | PASS |
| I | $-1.85\times10^{-14}$ | $3.83\times10^{-16}$ | $0.1$ | PASS |

Table 1. Matched-norm radial versus tangential held-out KL ratios (864 ratios each). Both medians sit at the float64 noise floor — the Instruct median is slightly negative from rounding — more than ten orders of magnitude below the kill gate, and track the analytical $(\varepsilon/\rho^2)^2$ scaling. Radial perturbations of the pre-normalisation stream are annihilated exactly as the resolvent predicts.

### 3.3 Experiment 2: the real 2-bit error is tangential

We decompose the *actual* 2-bit down-projection error $\Delta W(c)\,a$ into radial and tangential energy relative to the final pre-norm stream, and compare the exact linearised Fisher–RMSNorm risk (full Jacobian, Sherman–Morrison action, float64) against held-out KL across the clipping sweep $c \in \{0.35, 0.45, 0.55, 0.65, 0.80, 1.00\}$.

At round-to-nearest ($c = 1.00$), the radial energy fraction of the real quantisation error is $0.0025$ (B) and $0.0022$ (I) — the error is $99.75\%$/$99.78\%$ tangential. Across the sweep, held-out KL correlates with the tangential Fisher–RMSNorm risk at Pearson $0.998$ on both checkpoints, while the radial risk stays near $10^{-18}$ and total output $\ell_2^2$ correlates at only $0.14$/$0.09$. The KL at $c = 1.00$ reproduces the round-to-nearest value exactly ($0.617648$ B, $0.636181$ I). Weight MSE and raw output error do not track the collapse; the tangential Fisher–RMSNorm risk does.

### 3.4 Experiment 3: coupled tangential–Kronecker clipping

We compare per-block clipping objectives on the identical grid and block budget. RAW minimises the raw embedding Gram; ACT_DIAG the gain-weighted Gram with the diagonal activation second moment; KRON_SIGMA the full per-block $128\times128$ activation covariance with input-only weighting; TANG_KRON couples that full covariance with tangential Fisher–RMSNorm output-row weights (the diagonal of the calibrated output metric); and three SHUFFLED_SIGMA nulls permute the covariance columns across blocks, preserving eigenvalues and destroying alignment. The promotion gate, fixed in advance, required a KL at most $0.97\times$ the best existing objective on *both* checkpoints and strictly below all three nulls.

| Objective | KL (B) | KL (I) | Arith (B) | Arith (I) | Mean $\alpha$ (B/I) |
|---|---:|---:|---:|---:|---:|
| FP32 reference | 0.000000 | 0.000000 | 140 | 141 | — |
| RTN | 0.617648 | 0.636181 | 116 | 133 | 1.000 / 1.000 |
| RAW | 0.126903 | 0.139366 | 135 | 139 | 0.599 / 0.599 |
| ACT_DIAG | 0.123329 | 0.125367 | 138 | 140 | 0.502 / 0.499 |
| KRON_SIGMA | 0.128243 | 0.130359 | 138 | 140 | 0.509 / 0.508 |
| SHUFFLED_SIGMA (0/1/2) | 0.122603 / 0.148661 / 0.122522 | 0.136302 / 0.148863 / 0.132601 | 137 / 138 / 137 | 139 / 139 / 139 | 0.579–0.581 / 0.574–0.581 |
| **TANG_KRON** | **0.116443** | **0.118210** | **140** | **141** | 0.508 / 0.503 |

Table 2. Held-out 2-bit KL (766 prose positions, natural logs) and exact arithmetic recovery (out of 142) for the final down projection. FP32 references: NLL $3.399017$ (B), $3.443505$ (I); PPL $29.934664$ / $31.296459$.

Two negative results are as informative as the positive one. First, KRON_SIGMA — the full input covariance without the tangential output weighting — is *worse* than the diagonal ACT_DIAG on both checkpoints ($0.128243$ vs $0.123329$ B; $0.130359$ vs $0.125367$ I): adding covariance detail without the output metric hurts, which is exactly the order-reversal obstruction of Proposition 4(a) showing up live. Second, all three shuffled nulls lose to TANG_KRON on KL on both checkpoints, so the gain comes from the specific column alignment of the activation covariance with the tangential output metric, not from covariance noise or eigenvalue structure. TANG_KRON passes the promotion gate on both checkpoints: $0.116443$ and $0.118210$ against thresholds $0.119630$ and $0.121596$ — a $5.58\%$/$5.71\%$ KL reduction over ACT_DIAG and $5.30\times$/$5.38\times$ over round-to-nearest — while recovering the exact FP32 arithmetic counts ($140/142$ B, $141/142$ I) at 2 bits with zero custom loader. The word-format arithmetic panels remain at ceiling; the recovered counts are in the digit formats.

![Figure 1: The final RMSNorm Jacobian is a rank-1 Woodbury–Tikhonov resolvent whose radial eigenvalue annihilates radial error as epsilon tends to zero, while the softmax–Fisher curvature is a congruence of the spherical projector whose Hellinger isometry (factor 4, curvature 1/4, inertia (V-1,0,1)) does not cancel. The surviving tangential metric is what the coupled clipping rule prices.](figures/fig1_operator_bridge.svg)

![Figure 2: Left: matched-norm radial versus tangential held-out KL ratios sit at the float64 noise floor (medians 9.22e-15 Base, -1.85e-14 Instruct) against the theoretical (epsilon/rho^2)^2 prediction and the 0.1 kill gate. Right: the actual 2-bit down-projection error at round-to-nearest is 99.75% (Base) and 99.78% (Instruct) tangential in energy.](figures/fig2_radial_vs_tangential.svg)

![Figure 3: Held-out 2-bit KL of the final down projection for each clipping objective on both checkpoints (grey ticks mark the three shuffled nulls), with exact arithmetic recovery out of 142. The coupled tangential–Kronecker rule is the only objective that beats every input-only baseline and all nulls on both checkpoints while matching the FP32 arithmetic counts.](figures/fig3_tang_kron_benchmark.svg)

## 4. Architectural transfer to training speedruns, and scope boundaries

The same operator boundary maps onto the NanoGPT speedrun line. On the reference training stack (commit `4ea6b93`) [modded_nanogpt_2024], the value-residual path has an affine numerator over a quadratic RMSNorm denominator, so the winner-interval theorem of Paper 2 applies unchanged; squared-ReLU architectures have a PSD diagonal Jacobian that removes the SwiGLU gate-switch mechanism entirely [shazeer2020glu, so2021primer]. The public frontier — $153$ runs across $18$ models at the Prime Intellect speedrun leaderboard [primeintellect_speedrun], and Epoch AI's processed record of $67.7\times$ (2,700 s to $39.9$ s) [epoch_speedrun] — is a time-to-target quantity, not the deterministic CPU evaluation used here, and we draw no speedup inference from it. Our operator-map notes are archived as a public pull request [train_pr6], and the clipping rules as companion pull requests in the quantisation repository [quant_pr205, quant_pr207].

The obstructions are equally specific. ANVIL-style filters act on the gradient Gram, not the activation/Fisher curvature, so no curvature claim transfers. A degree-6 polynomial filter cannot equal a Tikhonov resolvent beyond seven spectral points. Softcap and MUDD-style gates break the frozen-gate linearity that the interval and resolvent theorems assume. And our live validation is deliberately narrow: a single tensor (the final down projection) at 2 bits, on CPU, in exact FP32/FP64. TANG_KRON uses the *diagonal* of the output Fisher–RMSNorm metric as row weights; the full $1536\times1536$ output-metric coupling is CPU-infeasible in this budget and remains obstructed, not falsified. With only about $170$ calibration tokens, full $128\times128$ block covariances are noisy — which is why the shuffled nulls, not any absolute covariance estimate, are the control. Other layers, other bit widths and other model families are untested here.

## 5. Conclusion and next experiments

The two earlier papers were slices of one operator: the final RMSNorm readout is a rank-1 Tikhonov resolvent, its radial direction cancels to leading order, and its tangential Fisher curvature survives with exact, non-cancelling geometry. The cancellation law is exact and was confirmed live at the noise floor; the naive explanations — per-block MSE, diagonal input covariance, blanket spherical geometry — each failed an exact test, two of them on the live model. The coupled tangential–Kronecker rule converts that geometry into a clipping objective that beats every input-only baseline and three matched nulls on both checkpoints while restoring exact FP32 arithmetic at 2 bits with no custom loader. What we do not have is multi-layer evidence, a third model family, or any throughput claim, and we claim none.

The falsifiable next checks are: (1) multi-layer coupled clipping, extending the same tangential–Kronecker objective beyond the final down projection at matched block budgets; (2) a third model family exchange test of the $S_G < S_V < 4S_G$ prediction; (3) value-residual prefix hoisting in the speedrun stack, with a kill gate on cached-source drift; and (4) a full output-metric coupling study once compute allows it, which would either confirm or falsify the remaining diagonal approximation in TANG_KRON.

## Data availability

Artifacts and code live at https://github.com/Moissanite-Labs/interp and https://github.com/Moissanite-Labs/quant. All exact identities were verified in zero-float rational arithmetic ($345$ checks) with byte-identical output across three interpreter modes; all live measurements come from deterministic CPU evaluation with fixed seeds. Checkpoint revisions, tokenizer, panels and the quantiser are as specified in Paper 2 [arifuddin2026value].

## References

- [arifuddin2026sleep] A. Arifuddin. *Sleep Consolidation as Spectral Filtering: Woodbury–Tikhonov Resolvent Bounds for Continual Adaptation.* Moissanite Labs, 2026. https://www.alphaxiv.org/abs/2612.sleep-consolidation-woodbury-tikhonov-filtering ; code: https://github.com/Moissanite-Labs/interp
- [arifuddin2026value] A. Arifuddin. *When a Value Brake Fails to Predict Bit Allocation in Qwen2.5.* Moissanite Labs, 2026. https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25 ; code: https://github.com/Moissanite-Labs/interp
- [quant_pr205] Moissanite Labs. *Tangential–Kronecker clipping for low-bit down projections (pull request 205).* 2026. https://github.com/Moissanite-Labs/quant/pull/205
- [quant_pr207] Moissanite Labs. *Tangential–Kronecker companion study (pull request 207, commit 698cb122a840).* 2026. https://github.com/Moissanite-Labs/quant/pull/207
- [train_pr6] A. Arifuddin. *NanoGPT speedrun operator map (pull request 6).* Moissanite Labs train, 2026. https://github.com/Moissanite-Labs/train/pull/6
- [modded_nanogpt_2024] K. Jordan, J. Bernstein, B. Rappazzo, B. Vlado, Y. Jiacheng, F. Cesista, B. Koszarsky. *modded-nanogpt: Speedrunning the NanoGPT baseline.* 2024, commit 4ea6b93. https://github.com/kellerjordan/modded-nanogpt
- [primeintellect_speedrun] Prime Intellect. *NanoGPT Speedrun.* 2026. https://www.primeintellect.ai/research/nanogpt-speedrun
- [epoch_speedrun] Epoch AI. *AI impacts observatory: NanoGPT speedrun record training time.* 2026. https://epoch.ai/data/nanogpt-speedrun-record-time
- [zhang2019rmsnorm] B. Zhang, R. Sennrich. *Root Mean Square Layer Normalization.* arXiv:1910.07467, 2019. https://arxiv.org/abs/1910.07467
- [amari2016infogeom] S. Amari, H. Nguyen. *Information Geometry: Methods and Applications.* Springer, 2016.
- [sherman1950] J. Sherman, W. Morrison. *Adjustments of inverse matrices.* Journal of the ACM 1(4), 1950.
- [woodbury1950] M. Woodbury. *Converting A + BC into (A⁻¹ − A⁻¹B(I + C⁻¹A⁻¹B)⁻¹C A⁻¹).* Stanford Computer Laboratory, WR-160, 1950.
- [frantar2022gptq] E. Frantar, S. Ashkboos, T. Hoefler, D. Alistarh. *GPTQ: Accurate Post-Training Quantization for Generative Pre-trained Transformers.* ICML 2023. arXiv:2210.17323. https://arxiv.org/abs/2210.17323
- [lin2024awq] J. Lin, W. Tang, H. Milanova, et al. *AWQ: Activation-aware Weight Quantization for LLM Compression and Acceleration.* MLSys 2024. arXiv:2306.00978. https://arxiv.org/abs/2306.00978
- [xiao2023smoothquant] G. Xiao, J. Lin, W. Tang, H. Milanova, et al. *SmoothQuant: Accurate and Efficient Post-Training Quantization for Large Language Models.* ICML 2023. arXiv:2211.10438. https://arxiv.org/abs/2211.10438
- [qwen25family2024] Qwen Team. *Qwen2.5: A Party of Foundation Models.* September 2024. https://qwenlm.github.io/blog/qwen2.5/
- [shazeer2020glu] N. Shazeer. *GLU Variants Improve Transformer.* arXiv:2002.05202, 2020. https://arxiv.org/abs/2002.05202
- [so2021primer] D. So, M. Chen, Q. V. Le, J. Dean. *Primer: Searching for Effective Architectures Across Model Scale.* NeurIPS 2021.
