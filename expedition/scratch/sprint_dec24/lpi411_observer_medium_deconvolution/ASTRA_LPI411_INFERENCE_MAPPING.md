# LPI-411 · Track B | What can a local inference observer recover?

**Decision. Keep SphereMap v4.** First test a single output correction on a known four-bit projection. Next test whether a prefix sample predicts KV error on different positions. For depth, predict the cost of stopping from paired early and late states. A small update alone can mean the answer has yet to arrive.

**Evidence boundary.** CPU arithmetic and the nine synthetic cases below ran locally. The silicon numbers attributed to prior strikes are historical. [The three new experiments](#strike11) have an [offline launcher](run_strike11.sh) and [implementation and scorer](strike11.py). All three are **unrun**. No board query, GPU library import, checkpoint load or hardware measurement was performed in Track B. The 2% latency and 5.8 GiB requirements are acceptance limits. Exact future percentages and peak VRAM cannot be derived from FLOPs.

## 1 · Law 5, from bare operators to seven sites

### Stage A

The [companion inverse theory](OPUS56_LPI411_INVERSE_THEORY.md) develops the domain-free operators in §§1–2. The tests here specify what is observable in an inference run.

Let \(s\) denote the desired statistic, \(y=H_c(x)+\eta_c\) the observation under condition \(c\), and \(u\) any additional information available at deployment. A proposed correction must identify the **reference**, how to produce **paired** observations at the same input, which component is predictable out of sample, and which transformation destroys that predictability while preserving cost or spectrum. Neither an interesting covariance of \(y\) nor a familiar scientific name supplies a reference.

* For a linear map, \(x,x+v\) are indistinguishable when \(v\in\ker H\) and the conditional noise laws agree. For a nonlinear map use identical observation laws or fibers. Near-zero singular values imply unstable recovery. A prior can estimate conditional means in missing coordinates without recovering individual missing realizations.
* With fixed side information, \(I(s;f(y,u)\mid u)\le I(s;y\mid u)\). A better decision rule can lower risk. A pilot, a second view or a retained input changes the information set. White noise can still be shrunk using a signal prior. It supplies no preferred cancellation direction by itself.
* For \(y=Hx+\eta\), independent centered noise with \(N\succ0\) and signal covariance \(S\succ0\), the linear minimum-MSE estimate solves
  \[
  (H^\top N^{-1}H+S^{-1})\hat x=H^\top N^{-1}y.
  \]
  This is weighted Tikhonov regularization and a Gaussian posterior mean under a joint Gaussian law. For correlated errors use the actual cross moments. For several views stack the \(H_i\) and use the **joint** noise covariance. The undetectable subspace is \(\cap_i\ker H_i\). Repeating a deterministic view adds no independent evidence.

### Stage B

PASS means an identifiable experiment exists for the stated component. The [preregistered](PREREGISTRATION_LPI411.md) K1 structure gate still requires held-out advantage over a matched null, K2 limits the claim to observable directions, and K3 requires measured quality and cost. No row has passed K3 here.

| Site | Signal and actual observation | Structure, loss and admissible inverse | Law 5 and verdict |
|---|---|---|---|
| 1. Tokenizer / input aperture | \(x\) is the original byte string. \(y=P_L T(N(x))\) for normalization, segmentation and truncation. \(\eta=0\) for a deterministic codec. | A bijective byte codec already has a decoder. Normalization collisions, replacement IDs and omitted suffixes have identical observations. Overlapping source windows help only if separately acquired. No spectral deblur can restore omitted bytes. | **FAIL · METAPHOR_KILL** for recovering text from one lossy ID stream. |
| 2. Embedding / unembedding readout | One-hot \(x\mapsto Bx\). For clean final state \(h\), observe \(\tilde h=Ah+b+n\), logits \(z=U\tilde h+c\). Estimate \(A,b,n\) only against paired clean states. | Distinct embedding columns are identifiable on one-hots even if \(B\) is rank deficient on mixtures. \(U\)'s kernel and constant shifts after softmax are invisible to probability observations. Use dark subtraction, flat-field gains or covariance regression before the head. Tied weights alone imply no inverse. | **PASS · SCOPED** for measured readout drift. **Kill** generic embedding inversion and unconditional whitening. |
| 3. Position / RoPE / context dispersion | \(x=(q_i,k_j)\), \(H=(R_i q_i,R_j k_j)\), plus finite-precision error. Score \(q_i^\top R_i^\top R_j k_j/\sqrt d\). | Orthogonal rotations have inverses \(R_i^\top\) before contraction. Undoing intended relative phase changes the computation. A known wrong position ID can be rephased by \(R_{\rm true}R_{\rm used}^\top\). A scalar score, discarded keys or identical sampled phases cannot reveal unique positions. Causality of a mask supplies neither an LTI response nor the analytic transfer data needed for Kramers–Kronig reconstruction. | **FAIL · METAPHOR_KILL** for dispersion inversion. Repair a measured indexing fault directly. |
| 4. Residual-stream depth propagation | \(x=h_0\), \(H=F_{L-1}\circ\cdots\circ F_0\), \(F_i(h)=h+f_i(h)\). Paired deviation obeys \(\delta_{i+1}=F_i(h_i+\delta_i)-F_i(h_i)+e_i\) with \(e_i=\hat F_i(\hat h_i)-F_i(\hat h_i)\). | First order transport uses \(I+J_{f_i}\). Local null directions and cross-layer error correlations matter. If \(f_i\) is contractive, fixed-point inversion of one clean block is possible but targets its input. Paired intermediate views can regress a final error or support tomography only with a common latent and rank gain. | **PASS · SCOPED** for transporting measured errors. **Kill** treating intended feature changes as additive noise. |
| 5. Attention / KV-cache interference | \(x=(q,K,V)\). \(a=\mathrm{softmax}(Kq/\sqrt d+m)\), \(o=V^\top a\). Observe \(\hat o=(V+\Delta V)^\top\hat a\) with \(\hat a\) computed from perturbed keys/query. | With fixed \(a\), components satisfying \(\Delta V^\top a=0\) are hidden in one output. Softmax ignores common score offsets. Retained pre-rounding rows give paired observations. Use differential common-mode subtraction or a pilot conditioned on head and position. A large sink weight can be functional. | **PASS · HIGH_LEVERAGE** for measured cache error. **Kill** generic removal of sinks and reconstruction of arbitrary histories from \(o\). |
| 6. Quantized weight channel | Activation \(x\), desired \(s=Wx\), \(y=\hat W x+\eta\), \(\hat W=W+E\). Static error \(Ex\) is correlated with the input. \(\eta\) covers separate arithmetic error. | Known paired maps permit reduced-rank regression or scale folding. Exact output recovery from \(y\) alone in the noiseless linear case requires \(\ker\hat W\subseteq\ker W\) on the input subspace. Packed codes alone cannot identify all original weights. | **PASS · HIGH_LEVERAGE** for paired output repair. Strongest candidate. |
| 7. Looped / equilibrium adaptive depth | Target \(s=z_4\) or late loss. Early observation \(z_k=H_k(s,c)+n_k\) is a **fitted statistical** model of exits from \(h_{k+1}=h_k+\tanh(\alpha)B(h_k,c)\). | Repeated states share errors. Estimate an innovation and posterior risk using full trajectories. Identical prefixes can still require different answers. Continuing buys a new computation. A fixed point need not be correct. | **PASS · SCOPED** for conditional stopping. **Kill** a universal small-update exit rule. |

## 2 · Four mechanisms and their costs

### A · Static output repair on SphereMap v4

**Why Strike 9 matters.** [Receipt `2](../gpu_strike9_delta_ssclv_v51_and_lang_eq/GPU_STRIKE9_RECEIPT.md) evaluated 2,048 targets at test offset 180224 after a validation search. [Packing code](../gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/src/packing.py) scales columns before signed block rotation and compensates the input. The selected exponent was 0.75, reduced to 0.375 in output layers, with a 1% floor.

| Fit | Teacher KL ↓ | Teacher Top-1 % ↑ | Raw PPL ↓ | Fitted PPL ↓ |
|---|---:|---:|---:|---:|
| v4 | 0.051950 | 87.988281 | 21.016333 | 20.269975 |
| v5.1 | 0.048625 | 88.671875 | 21.100988 | 20.366473 |

For teacher logits \(z\), label \(t\), \(p=\mathrm{softmax}(z)\), perturbation \(d\), \(q=\mathrm{softmax}(z+d)\), the following identity is exact at temperature one.

\[
\ell_t(z+d)-\ell_t(z)=D_{\rm KL}(p\Vert q)+(p-e_t)^\top d.
\]

Thus v5.1 minus v4 has **−0.003325** nats KL, **+0.004020** raw NLL and an implied **+0.007345** change in the label-dependent linear term, to receipt precision. The fitted NLL delta is **+0.004749**. Use transformed logits to redo the decomposition after temperature fitting. Top-1 only tests ordering. Labels sampled from the teacher cancel the linear term in expectation, with no such guarantee on finite text.

For small logit shifts the KL term is \(\tfrac12d^\top Fd+O(\|d\|^3)\), \(F=\mathrm{diag}(p)-pp^\top\). A layer error \(Ex\) enters through downstream Jacobian \(J\). With constant \(G=J^\top FJ\), its expected quadratic is \(\mathrm{tr}(GE\,\mathbb E[xx^\top]E^\top)/2\). Diagonal RMS misses cross terms \(E_{:i}E_{:j}^\top\mathbb E[x_ix_j]\), downstream mixing, state-dependent curvature and the signed label term. The logit Hessian is shared by NLL and teacher KL at the same point. A surprising label need not have large curvature. A nonlinear downstream NLL Hessian also contains \(\sum_j(p_j-1_{j=t})\nabla^2 z_j\).

**Causal limit.** The earlier α=0.25 run's hardest 21 targets contributed **−0.002325334** nats per token and the other 2,027 contributed **+0.016275523**. Those are different observations from the selected v5.1 test. The receipt cannot identify missing covariance, tails, distribution shift or validation selection as the unique cause. To distinguish them, freeze the reference and tail IDs before comparing, split the exact two terms by teacher-surprisal quantile and window, compare full versus diagonal covariance on identical residuals, then compare the local quadratic with exact downstream replays. A bulk-only regression falsifies a tail-only account.

**Best affine observer.** For column vectors write \(C_{ab}=\mathbb E[(a-\mu_a)(b-\mu_b)^\top]\). Minimizing squared error plus \(\lambda\|A\|_F^2\) yields

\[
\hat s=\mu_s+A(y-\mu_y),\qquad A=C_{sy}(C_{yy}+\lambda I)^{-1}.
\]

With independent additive noise, \(C_{sy}=W S\hat W^\top,\ C_{yy}=\hat W S\hat W^\top+N\) for \(S=C_{xx}\). The covariance \(ESE^\top\) alone **cannot** determine a correction. In one dimension \(W=1,\ E=\pm1/4,\ S=1\) gives identical error power and the same chosen quadratic metric, but inverse gains \(4/5\) and \(4/3\). Cross moments or signed pairs are essential. When \(x\) is retained, regress \(s-y\) on \(x\) instead to access directions lost in \(y\).

**Reduced-rank COSTAR.** Center \(e=s-y\) and predictor \(u=y\) or \(x\). Minimize \(\mathbb E\|G^{1/2}(e-Du)\|^2+\lambda\|G^{1/2}D\|_F^2\) for fixed \(G\succ0\) with rank at most \(r\). Let \(LL^\top=C_{uu}+\lambda I\), \(B=G^{1/2}C_{eu}L^{-\top}\). Completing the square leaves \(\|G^{1/2}DL-B\|_F^2+\mathrm{const}\). Truncated SVD gives

\[
D_r=G^{-1/2}[B]_r L^{-1}=UV,\qquad \hat s=y+UVu+\mu_e-UV\mu_u .
\]

The squared singular values beyond \(r\) sum to the excess penalized loss over full rank. Use a positive floor for a singular metric or restrict to its support. A fixed damped calibration average of \(J^\top FJ\) is a surrogate. For a fixed linear NLL term \(g^\top(Du-e)\), replace \(e\) by \(e-G^{-1}g\) before centering. Token-dependent \(G_i\) generally destroys the single-SVD solution. Strike 11 fixes \(G=I\) and uses exact end-to-end scores for acceptance. Ridge on the residual shrinks toward identity, whereas ridge on \(A\) shrinks toward zero.

**Rank zero.** Free bias gives \(\mu_e\). Per-row affine gain is \(a_i=C_{s_i y_i}/(C_{y_i y_i}+\lambda)\) with \(b_i=\mu_{s_i}-a_i\mu_{y_i}\). Without bias use \(\sum s_i y_i/\sum y_i^2\). Multiply all row group scales by \(a_i\) offline. A bias folds only where a bias already exists. A preprojection RMSNorm gain scales **columns**, cannot generally absorb row gains, and may feed other branches. A rotation and nonuniform gains need not commute. Recheck rounded scales and saturation.

**Cost convention.** Count \(2mn\) FLOPs per dense \(m\times n\) matvec with fused multiply-add counted as two, and distinguish resident parameters from logical traffic. For the single 3072-output layer at index 51, a bias-free 12288→3072 projection costs 75,497,472 mathematical FLOPs, 18,874,368 packed index bytes and 1,179,648 FP16 group-scale bytes at group 64, excluding rotations and tables. It runs once after the recurrent section. Rank \(r\) on the output adds \(4dr+2d\) FLOPs including bias and residual adds, and \(2(2dr+d)\) BF16 parameter bytes for \(d=3072\).

| Added path | FLOPs/token | Parameter bytes | Decode consequence |
|---|---:|---:|---|
| Folded gain | 0 | 0 incremental | Same kernel shapes, newly rounded scales |
| Bias only | 3,072 | 6,144 | One add if no fused epilogue |
| r4 | 55,296 | 55,296 | Two small projections plus residual |
| r8 | 104,448 | 104,448 | 102 KiB resident |
| r16 | 202,752 | 202,752 | 198 KiB resident |
| Full affine \(A\) | 18,877,440 | 18,880,512 | 18 MiB plus bias |

For r8, unfused bias-in-second-GEMV logical activation traffic is \(2(5d+2r)=30,752\) bytes including two reads of \(y\), latent write/read, intermediate write/read and final write. Cache hits and fusion change physical traffic. CPU calibration uses \(O(nd^2+d^3)\) work and \(O(nd+d^2)\) storage. A 4096×3072 FP64 array is 96 MiB. The historical 19.601765 tok/s implies 51.016 ms/token and **1.020 ms** of 2% headroom. Each extra 10 μs would cost 0.0196% there. The actual denominator is paired live v4. No MSE optimum proves simultaneous KL and both PPL wins.

### B · Dark frame, differential cancellation and colored noise

Use the same prefix, mask, position, layer and head on both paths. Define \(n=\tilde h-h\), \(b=\mathbb E n\), \(N=C_{nn}\) and \(S=C_{hh}\). A BOS, repeated space or empty-prefix surrogate gives \(d=\mathbb E_{\rm probe}[\tilde h-h]\). An empty sequence can have no hidden state. A raw BOS vector contains learned signal. On independent calibration records,

\[
\hat h=\tilde h-\alpha d,\quad
\alpha_*=\frac{d^\top G b}{d^\top Gd},\quad
\Delta R=\alpha^2 d^\top Gd-2\alpha d^\top Gb.
\]

Skip a zero denominator. Unit subtraction needs \(2d^\top Gb>d^\top Gd\). A flat field fits channel gains with a paired variation in input level. At logits, subtracting \(U d\) is equivalent only across a fixed linear readout. A constant logit shift is an exact null. Compare the centered component.

For a shared nuisance \(n_i=A_i c+\epsilon_i\), obtain a centered reference \(r=Bc+\xi\) from **observable** residuals. The minimum linear residual covariance after subtracting \(Lr\) uses \(L=C_{n_i r}C_{rr}^{\dagger}\), leaving \(N_i-C_{n_i r}C_{rr}^{\dagger}C_{r n_i}\). This is the usable differential principle in the VLBI analogy. Another raw head can include target signal. Measure held-out leakage, swap heads and compare to a norm-matched shuffle. A reference requiring the clean model on every decode fails the cost test.

**Whitening versus signal recovery.** The transform \(N^{-1/2}\) gives unit noise covariance on the supported space. It belongs in the residual metric or a matched detector. For centered \(y=x+n\) with uncorrelated \(x,n\), let \(N^{-1/2}SN^{-1/2}=Q\,\mathrm{diag}(\rho_i)Q^\top\). The generalized eigenvectors satisfy \(Sv_i=\rho_i Nv_i\). The LMMSE map is

\[
S(S+N)^{-1}=N^{1/2}Q\,\mathrm{diag}\!\left(\frac{\rho_i}{1+\rho_i}\right)Q^\top N^{-1/2}.
\]

For correlated quantization error replace \(S\) in the numerator by \(S+C_{xn}\) and the denominator by \(S+N+C_{xn}+C_{nx}\). A gain \(a\) in one noise-normalized mode has risk \((1-a)^2\rho+a^2\). Relative to leaving it alone, **for \(0\le a<1\) shrinkage helps iff \(\rho<(1+a)/(1-a)\)**. Gain above one hurts in that model. At \(a=1/2\) the boundary is 3. For arbitrary readout geometry compare
\[
\mathrm{tr}\,G[(A-I)S(A-I)^\top+ANA^\top-N]<0
\]
under zero cross covariance, or evaluate the full paired risk. A large condition number alone cannot decide this inequality. Even optimal expected MSE shrinkage can hurt a particular label.

* For a known template \(q\) in Gaussian noise with equal covariance and hypotheses \(k=n\) versus \(k=q+n\), the log likelihood ratio is \(q^\top N^{-1}k-\tfrac12q^\top N^{-1}q\). The constant cancels across candidates sharing \(q,N\). With a learned query and key, changing \(q^\top k\) to \(q^\top N^{-1}k\) changes the learned geometry. Test score temperature separately. A common key error adds a common score and cancels exactly. A common value error passes through with gain one.
* A large sink can amplify a biased value. First order, \(\Delta o=\Delta V^\top a+V^\top(\mathrm{diag}(a)-aa^\top)(\Delta Kq+K\Delta q)/\sqrt d\). Sampling must cover attended rows. Uniform means may fail when attention concentrates elsewhere. Label-free calibration still costs paired computation.
* Blind \(U N^{-1/2}h\) changes signal as well as noise. A fixed transform can be multiplied into an untied, dense head offline. A tied or packed head may require duplicate storage or repacking. For 131072×3072 a duplicate BF16 head costs 768 MiB. A standalone dense 3072-wide transform costs 18,874,368 FLOPs and 18 MiB BF16, a diagonal gain plus shift 6,144 FLOPs and 12,288 parameter bytes. A 64-wide query precision multiply costs 8,192 FLOPs and 8,192 FP16 bytes per distinct matrix before scoring, or 64 FLOPs and 128 bytes if diagonal. A fixed post-RoPE metric generally cannot fold through position-dependent rotations. At the historical Dory rate a 100 μs addition would be 0.196%. No free dense transform is assumed.

### C · Prefill pilots and the anisoplanatic limit

Suppose \(y_i=(H_0+\sum_j\theta_j B_j)x_i+n_i\). For known pilots stack \(P_{i:j}=B_j x_i\) as block columns. A single weighted update is
\[
\hat\theta=(P^\top N^{-1}P+\lambda I)^{-1}P^\top N^{-1}(y_{\rm pilot}-H_0 x_{\rm pilot}).
\]
Only excited directions can be identified. One token cannot estimate an unrestricted matrix. Inserting text changes the very attention pattern being measured. Prefer simultaneous pre-rounding and post-rounding samples from existing rows, with clean values discarded after prefill.

For a scalar centered pilot residual \(p\) and target error \(t\), applying \(t-gp\) changes MSE by \(g^2\sigma_p^2-2g\rho\sigma_p\sigma_t\). The optimum \(g=\rho\sigma_t/\sigma_p\) saves fraction \(\rho^2\). Unit gain needs \(\rho>\sigma_p/(2\sigma_t)\). Equal variance and \(\rho=1/4\) means **50% worse** under unit subtraction. With head or position decorrelation even a high-SNR pilot can be useless. Differential comparisons must use disjoint pilot and target rows. RoPE phase, sink skew and K errors each need their own target. The planned experiment isolates V.

**Concrete pass.** One prefix of \(L=192\) rows, \(d_v=128\), \(m=32\) sampled rows. Estimate the mean clean-minus-rounded residual \(p\). Apply \(\mu_t+g\odot(p-\mu_p)\) to all rows, where \(g\) is learned by diagonal ridge on other prefixes. The correction beyond rounding takes \(md_v+(m-1)d_v+d_v+3d_v+Ld_v=33{,}152\) scalar arithmetic operations per prefix, counting mean scaling as one multiply per channel. This is 518 per emitted token over 64 tokens. Stored FP32 parameters take 1,536 bytes. Two gathered FP32 blocks occupy 32 KiB together, one full FP32 block 96 KiB. Two sample reads and a prefix read/write need at least 224 KiB of logical data access before intermediate materialization, parameters and indices. A compressed cache would need a separate offset or requantization. The pilot experiment stores BF16 after simulation, so it measures fidelity and intervention cost only. A 1 ms pilot on a 1 s request costs 0.1%. The measured gate is \(100(T_{\rm pilot}/T_{\rm raw}-1)\le2\%\), including prefill.

### D · Innovation risk for a looped model

For a latent \(s_k=A s_{k-1}+w_k\), measurement \(m_k=H s_k+v_k\) with independent centered process and measurement errors, the usual predictor and update are

\[
P^-=AP^+_{k-1}A^\top+Q,\quad \nu=m_k-H\hat s^-,\quad
S_\nu=HP^-H^\top+R,\quad K=P^-H^\top S_\nu^{-1},
\]
\[
\hat s^+=\hat s^-+K\nu,\quad P^+=P^--KS_\nu K^\top .
\]

Normalized innovation squared \(D=\nu^\top S_\nu^{-1}\nu\) has mean equal to effective dimension under correct centering and covariance. A chi-square threshold additionally needs Gaussianity. A raw update score \(\Delta h^\top R_\Delta^\dagger\Delta h\) uses \(R_\Delta=R_k+R_{k-1}-C_{k,k-1}-C_{k-1,k}\) for differenced measurement noise. Its expected excess over dimension is the squared whitened deterministic update for additive unbiased noise. It is a Kalman innovation only when the predictor and covariance agree. Reusing weights or caches correlates errors. In a fixed linear Gaussian model the covariance decrease is independent of the realized innovation.

**A stopping decision needs remaining risk.** With a fixed quadratic loss metric, a posterior over the fully computed state has early estimate risk \(\|z_2-\hat s^+\|_G^2+\mathrm{tr}(GP^+)\). Stop when the expected avoidable loss falls below the time and energy price, or take the greatest coverage satisfying a validation loss budget. If successive hidden updates contract by a known factor \(c<1\), the unresolved distance is at most \(c\|\Delta h_k\|/(1-c)\). A damped residual alone gives no such certificate.

**Direct test of the premise.** [Strike 10 Exp 3](../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/PROMPT_GPU_STRIKE10.md) became [this implementation](../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src/depth.py). Each update reads one parent. Pointer embeddings are zero, the maps are bias-free and the answer lives in a literal. By induction a final query more than two edges away has \(h_1=h_2=0\) before the answer arrives. Its update and margin are both zero. A small-update exit would select **precisely unresolved hard queries**. The three existing `depth-{11,22,33}.json` records give fixed B and margin C 2,048/2,048 correct each. There is no accuracy headroom on those samples. Earlier Strike 9 WikiText A beat B on average. That does not logically preclude adaptive selection when per-example losses cross.

**Operational estimator.** On separate paired trajectories let \(f=z_1,\ u=z_2-z_1,\ e=z_4-z_2\). Fit affine conditional predictions \(a(f),b(f)\) for \(u,e\) by ridge. With \(\nu=u-a(f)\), \(r=e-b(f)\), \(S=C_{\nu\nu}+\lambda I\), use
\[
\hat e=b(f)+C_{r\nu}S^{-1}\nu,\qquad
R=\|\hat e\|^2+\mathbb E_{\rm cal}[\|r-C_{r\nu}S^{-1}\nu\|^2\mid D\ {\rm quartile}].
\]
This is one linear conditional update with a binned residual trace. It estimates late-logit disagreement. It does not estimate physical sensor noise, prove Gaussianity or bound true NLL. Check held-out loss directly. Compare to isotropic precision, permuted covariance, scrambled residual trajectories, small-update and margin policies. Use the same live path at inference with no \(z_4\) leakage.

**Budget.** Four 32×32 FP32 matrices cost 16,384 bytes, three means, three cuts and four traces add 412 bytes. The gate uses 8,192 matrix FLOPs, 128 reduction FLOPs counting 32 FMAs per dot, 192 vector additions/subtractions and one scalar sum, plus comparisons, indexing and sign change. Computing \(z_1\) requires another 32×256 readout, 16,384 FLOPs and 32 KiB of logical FP32 weights, plus normalization. The current code normalizes the head each call. For an \(n\)-element vector \(x/\max(\|x\|,\epsilon)\) count \(n\) squares, \(n-1\) adds, one square root, one max and \(n\) divides. Apply to 32 rows and one input, then 32 output multiplies. These are small kernels with potentially large dispatch costs. The pinned decision uses 4 bytes. If early cost including gating is \(T_p\), extra suffix cost \(T_s\), full cost \(T_4\) and exit probability \(p\), speed is \(T_4/[T_p+(1-p)T_s]\). To reach 1.25× requires \(p\ge1-(0.8T_4-T_p)/T_s\). At Strike 10 seed 11's historical 2,882.68 full queries/s, a 10 μs gate costs 2.88% of a full query. The new stressed denominator must be measured.

## 3 · CPU verification

[Source](verify_inference_deconv_toy.py) · [complete numeric output](toy_results.txt). CPython 3.14.8, standard library only, with `math.sumprod` requiring Python 3.12+. Exact rationals cover the scalar boundaries. Matrix arithmetic, softmax and printed scores use floating point. There are zero bare assertions. Normal equations, signed-basis equivariance, Jacobi convergence, truncated optimum, null norm and boundary checks raise explicit exceptions.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 HF_HUB_OFFLINE=1
set -e
for flags in '-I -B' '-I -O -B' '-I -B -W error'
do
  python3 $flags verify_inference_deconv_toy.py > .toy-replay
  cmp .toy-replay toy_results.txt
  sha256sum .toy-replay
done
rm .toy-replay
```

The three runs matched byte for byte. Stdout SHA-256 `e3bb42669c83c43f108402b4ad8266c0e50227c7ef74f0756c2d1ffb46d66685`. Source SHA-256 `d9b0dca3d2b446fe56d844798dc3c8a3cb7b000f8c92410c9ae6e756aee77b6e`.

**Design.** Seeds 411–419 cycle through linear, SiLU hidden features and six-key attention. Each has 1,024 calibration, 384 temperature-fit and 1,536 test records. A shared Gaussian shock with 4% fivefold scale excursions couples six channels, two amplified. Each 32×32 projection uses an orthonormal signed Hadamard rotation and a 16-level midrise row quantizer. The RMS arm uses exponent 0.75 and reciprocal compensation. This is a small analogue of the weighting intervention. It omits v4's group-64 codebooks and scale search. The MLP and attention channels quantize the output projection. Attention adds a 1.4 score preference to key zero. A fixed offset, sink-mass-dependent drift, rank-one colored noise and white noise are shared across quantizers. Labels are sampled once from clean teacher softmax. The tail is the 77 most surprising held-out labels under that teacher.

The full estimator uses \(\lambda=0.002\,\mathrm{tr}(C_{yy})/32\). Reduced-rank arms use the same ridge on the correction with a free mean. `null8` preserves the rank, singular values and dark estimate, changing output orientation by a signed permutation. `shuffle` changes the offset orientation only. `white` uses the actual calibration residual covariance, inverse square root scaled to unit RMS gain, centered and restored to the clean mean. It ignores signal geometry. Temperature uses 22 bisections in inverse temperature on [0.25,4]. These are exploratory synthetic fixtures, including seeds inspected during development. The hardware hypotheses are prospective.

**Joint metric reversal, linear 414.** Lower is better except for agreement. Tail units are nats per selected target.

| Arm | KL | Top-1 % | Raw PPL | Fitted PPL | Tail NLL |
|---|---:|---:|---:|---:|---:|
| Raw | 0.021926 | 80.208333 | 16.636512 | 16.644370 | 5.219229 |
| RMS | 0.021603 | 80.859375 | 16.707468 | 16.706016 | 5.218075 |
| Dark | 0.012555 | 85.156250 | 16.506261 | 16.515770 | 5.202657 |
| Wiener | 0.002563 | 94.010417 | 16.422592 | 16.424366 | 5.199407 |
| r4 | 0.005008 | 90.234375 | 16.431033 | 16.434315 | 5.196379 |
| r8 | 0.003846 | 92.122396 | 16.451055 | 16.453158 | 5.209530 |
| Matched null8 | 0.019477 | 81.705729 | 16.521978 | 16.535537 | 5.198320 |
| Shuffled dark | 0.033925 | 74.479167 | 16.920566 | 16.895718 | 5.251335 |
| r16 | 0.002869 | 93.294271 | 16.434329 | 16.436362 | 5.205557 |
| Blind white | 0.170392 | 49.869792 | 19.238379 | 19.086634 | 4.982708 |

**Other channels.** Each entry gives KL / raw PPL / fitted PPL.

| Arm | MLP 412 | Attention 413 |
|---|---|---|
| Raw | 0.020519 / 23.453223 / 23.374785 | 0.045621 / 16.343484 / 16.343408 |
| RMS | 0.020892 / 23.518683 / 23.427957 | 0.047170 / 16.359549 / 16.366637 |
| Dark | 0.009663 / 23.249683 / 23.254128 | 0.011676 / 15.810224 / 15.816998 |
| Wiener | 0.000958 / 23.121976 / 23.167698 | 0.002110 / 15.646909 / 15.648501 |
| r8 | 0.001553 / 23.128821 / 23.164408 | 0.003705 / 15.670333 / 15.672838 |
| Matched null8 | 0.015670 / 23.470736 / 23.442290 | 0.016583 / 15.875094 / 15.882296 |
| Blind white | 0.048302 / 24.185790 / 24.174668 | 0.195667 / 19.244612 / 19.039852 |

Dark, Wiener, r4, r8 and r16 each beat raw **and** RMS jointly on KL and both PPLs in 9/9 cases. r8 beat null8 and dark on all three in 9/9. Dark beat its shuffle in 9/9. Residual condition numbers ranged from 140.153784 to 308.901649. Blind whitening lost to raw on all three metrics in 9/9 yet reduced teacher-tail NLL in 9/9. Softening confident predictions can help selected surprising labels while hurting the bulk. The injected stable bias favors subtraction. At zero true bias a nonzero estimated offset adds risk under independent sampling.

**An isolated tail mechanism.** A separate designed binary witness has 200 common records with input \(2e_1\), offset −2.05 and 98 positive labels, plus one rare positive record with input \(0.8e_2\) and zero offset. The weight row starts \((1,0.29,0,\ldots)\). RMS scaling by relative factor \((0.4/\sqrt{200})^{0.75}\) makes both rotated levels round to the same code. The recovered second coefficient becomes zero. Use the same proportions in the calibration law and a grid of inverse temperatures 0.25 to 4 by 0.01. The rare feature is the tail of **input frequency**.

| Arm | KL | Agreement /201 | Raw PPL | Fitted PPL | Rare NLL |
|---|---:|---:|---:|---:|---:|
| Raw | 0.000509722 | 1 | 1.999353494 | 1.998607259 | 0.595262875 |
| RMS | 0.000232207 | 200 | 1.999825915 | 1.999602003 | 0.693147181 |

This proves a possible route to the split. Linear 414 shows a different route with *lower* teacher-tail NLL. For the exact rational check, signal/noise powers 1, 3 and 9 give blind half-gain risk deltas −1/2, 0 and +3/2 and Wiener risks 1/2, 3/4 and 9/10. Equal-variance unit pilots at correlations 1/4, 1/2 and 3/4 give deltas +1/2, 0 and −1/2. None of these establishes a gain on real text.

<a id="strike11"></a>
## 4 · GPU_STRIKE11 preregistration

**Future exclusive slot only.** From this directory, `python3 -I -B strike11.py` performs a CPU source check. The future command is `bash run_strike11.sh --exclusive-slot`. It creates a new local output directory, copies the Strike 10 source into it, adapts the copied launcher to build `project.cu` or `dispatcher.cu`, checks existing Dory digests and runs five serial guarded stages for three experiments. No edits to prior strikes. `python3 -I -B strike11.py <output-directory>` replays the decision rules. A missing stage, exception, cap violation or failed repeat check blocks a pass. The shell and Python sources were syntax checked, including the adapted launch path. Hardware execution and full input digest verification remain pending.

### Frozen resources and shared rules

* The cache check used only directory listings. Dory BF16 revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be` under `models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` has two shards. SphereMap v4 is `$HOME/hf-releases/dory-2.0-4b-spheremap-v4-lut4`, runtime `dory_lut4_v4`. Use [the pinned inputs](../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/results/inputs.json) and `Source("hybrid")`. The Hub's v3 directory is a different artifact.
* Qwen2.5-0.5B revision `060db6499f32faf8b98477b0a26969ef7d8b9987` under `models--Qwen--Qwen2.5-0.5B` has the 943 MiB checkpoint and tokenizer. Load explicitly from the snapshot with `local_files_only=True`. WikiText-2 raw v1 uses `datasets--Salesforce--wikitext` revision `b08601e04326c79dfdd32d625aee71d232d685c3`, all three Parquet splits present. Join text rows with two linefeeds, tokenize without added specials using each checkpoint's tokenizer. Offsets are zero-based token indices in each split. Log input hashes. The looped model is trained from the pinned local generator in memory. No remote looped checkpoint is needed.
* `HF_HUB_OFFLINE=1`, SM 86, 8 GiB RTX 3080 Laptop, guarded idle admission with 12 GiB free host minimum, 900 s guard timeout, expandable allocator and 4,800 MiB PyTorch limit. Require sampled board peak ≤5,939 MiB, zero tensor bytes after cleanup and <50 MiB after exit. The allocator cap excludes runtime memory. Sampling cannot certify sub-sample peaks. An overrun or OOM is a failed resource gate. Never co-reside the full BF16 Dory and v4. The Dory teacher uses streamed singleton weights, 32-logit-row tiles and CPU outputs. The local BF16 projection is 72 MiB. Strike 10's `quality-final` and `decode-final` sampled 3,311.19 and 3,715.19 MiB respectively. Qwen's nominal BF16 KV payload for 24 layers, 256 rows and 128 value/key coordinates is 3 MiB. The earlier depth runs sampled about 1.14 GiB. These sizes support feasibility only.
* Freeze the primary arm in advance. Report all controls. No test-selected ranks, temperatures, thresholds, prompt exclusions or reruns for favorable timing. Teacher KL and Top-1 use unscaled logits. Fit one inverse temperature per arm on validation only by 22 bisections over [0.25,4]. PPL is the exponential of pooled mean observed-token loss. Keep per-position and per-window scores. Report full paired vectors. These finite-slice engineering gates give no population-level significance claim.
* Batch one. Rotate all arms by one slot per round for one complete cycle. Use the same inputs within round. Record greedy IDs for generative arms, synchronized monotonic wall time, and live [100 Hz NVML](../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src/telemetry.py) power, memory, temperature and utilization. Trapezoid-integrate clipped bracketing samples to joules. Divide actual emissions or scored queries by joules. Accept only 90–110 Hz with ≤50 ms maximum interior gap in every timed window. Use medians of per-round latency, throughput and tok/J ratios separately. Never exchange a ratio of medians for a median of ratios. Count calibration separately from deployment. No amortization claim on short runs.
* **Uncontrolled laptop. Board only, excluding CPU and RAM.** Thermal state, fan curve, ambient temperature and dynamic power limits can change the readings. Poll frequency does not guarantee independent sensor updates. A marginal pass needs replication.

**Shared quality and cost gate for experiments 1–2.** The primary must strictly reduce KL, raw PPL and fitted PPL against **every** listed arm, lose ≤0.10 percentage point of teacher agreement versus raw, and beat raw in ≥62.5% of windows separately on KL, raw NLL and fitted NLL. Require median latency ratio ≤1.02 and tok/J ratio ≥0.98 versus uncorrected deployment. Record the same paired ratios against all nulls. The BF16 teacher is a scoring reference. Additional gates follow. One failed conjunction kills the corresponding claim.

### Experiment 1 · Dory v4, one static rank-8 correction

**Hypothesis.** The local error of `model.layers.51.mixer.down_proj` has signed dependence on its observable output that transfers to unseen text. This final nonrecurrent LUT4 site avoids multiplying overhead by four. Keep all other weights, kernels, four loops and per-loop decode cache fixed. This deliberately permits token changes, unlike Strike 10's exact kernel and speculative verification tasks.

1. Use 16×256 train targets starting 32768, 2×256 validation starting 24576, 8×256 test starting 212992. Prefix each window with ID 1 and shift the targets right to form inputs. Obtain full BF16 teacher logits separately. Capture \(y\) and \(Wx\) at the **same v4 input** on train. The difference isolates the local projection including its arithmetic, without upstream trajectory error. Fit A's rank-8 correction in FP64 on CPU with ridge \(0.01\,\mathrm{tr}(C_{yy})/3072\), store factors and intercept in BF16.
2. Compare raw v4, no-bias row gain clipped to [0.9,1.1] folded into FP16 scales, primary rank8, signed output permutation of the factors, shuffled calibration residual rows refit at rank 8 and norm matched, dark mean alone and signed shuffled dark. Use CPU Torch generator seed 411. Both rank nulls preserve the fitted mean response and use the same operations. Norm equality is before BF16 rounding.
3. Seven paired rounds. Prompt is ID 1 plus the first 32 tokens of the corresponding test window. Warm model and capture, take four untimed graph steps and time 64 greedy steps. This measures steady decode. Log all IDs. Count a different continuation as a changed model.
4. **PASS** requires the shared gate, validation local MSE below raw, both rank nulls and dark, relative KL reduction ≥0.5% and raw NLL improvement ≥0.0001 nat/token versus raw. Keep the gain arm as a separate zero-incremental-kernel test. A gain win cannot rescue a failed rank-8 primary.

**SOP-27 why-peel.** Need end-to-end NLL improvement → signed logit corrections on observed targets → local residual predictability → stable alignment beyond the same-spectrum null. If local MSE fails, reject this site/rank/calibration. If only MSE improves, reject local Euclidean error as a sufficient downstream objective. If only KL improves, compute the label-term remainder and tail split. If only timing fails, the unfused implementation missed its budget. A full pass rules out an offset-only or random-orientation explanation on this slice. It cannot establish that v5.1 failed specifically from covariance omission.

### Experiment 2 · Qwen, estimate prefix value error on disjoint rows

**Hypothesis.** Rounding produces a channel-dependent, prompt-specific common component. Pilot residuals should predict corrections on unseen positions better than a fixed dark frame or a scalar gain.

1. Use Qwen2.5-0.5B, BF16, SDPA, batch one. Use 128 train records starting 65536, eight validation starting 32768 and 32 test starting 131072. Each record has 257 IDs. Prefill positions 0–191. Feed 192–255 with the resulting cache and score 193–256, giving 2,048 held-out targets. Keep generated or teacher-forced suffix values unmodified.
2. In the **last attention layer only**, round each prefix value row \(v\in\mathbb R^{128}\) with \(s=\max(\|v\|_\infty,10^{-6})/7,\ Q(v)=s\,\mathrm{clip}(\mathrm{round}(v/s),-7,7)\). One symmetric signed four-bit simulation, 15 codes, BF16 storage. Keys and positions stay fixed. The teacher uses original V. Raw uses \(Q(v)\). No cache bandwidth or packed-memory win can be claimed.
3. Let \(p\) be mean \(v-Q(v)\) on indices 0,6,…,186 and \(t\) the mean on the other 160. Fit \(g_j=C_{p_jt_j}/(C_{p_jp_j}+0.1\,\mathrm{tr}(C_{pp})/128)\). Apply C's one-step correction during prefill only. Use the same calibration means across pilot controls. Compare raw, static \(\mu_t\), a 192-row repeated-space paired frame, permuted \(\mu_t\), primary pilot, permuted gains, norm-matched gains from shuffled target records, and a pooled isotropic regression gain. Seed 411. The uniform target is a cheap proxy for the attended target. Report the failure if they disagree.
4. Eight rotating rounds on the first eight test prefixes, one eight-token warmup per arm, then 64 greedy outputs including prefill and calibration in each request. **PASS** requires the shared gate, ≥2% relative KL reduction and ≥0.00001 nat/token raw improvement. On disjoint rows require \(\sum\|t-\hat t\|^2/\sum\|t-\mu_t\|^2\le0.95\), strictly lower than permuted, scrambled and isotropic controls, and <1 separately for both KV heads.

**SOP-27 why-peel.** Need next-token gain → attention-weighted error reduction → shared bias across rows → nonzero pilot/target cross moment. No disjoint transfer kills this pilot footprint. Transfer without KL gain points to weak or misweighted downstream coupling. Static dark tying pilot kills the need for online calibration. Isotropic tying it kills the channel-specific claim. A pass establishes transfer for this prefill V corruption only. It cannot establish long-range RoPE dispersion, key recovery or benefits on unmodified Qwen.

### Experiment 3 · Looped pointer LM, conditional innovation against margin

**Hypothesis.** Once the exact zero embedding shortcut is disturbed, a covariance-aware estimate of late disagreement can improve the margin policy at matched cost. Hold the trained models fixed across policies. No new training objective, lookup drafting or dispatch optimization is being tested.

1. Reuse Strike 10 `depth.py`. For each seed 11, 22, 33 train dedicated A2, B4 and shared C with weights 0.35 at exit 2 and 0.65 at exit 4. Use 400 batches of 64 histories, length 128, width 256, 32 answer classes, train generator seed \(1000+s\). Calibration, validation and test each use 2,048 fresh histories from \(41000+s,42000+s,43000+s\). Reject duplicate inputs. The expected mix is 65% one/two hops and 35% three/four. Score only the final query.
2. Log the clean hard zero-update fraction on calibration. Then set embedding row zero to **row 1 divided by 32** in each frozen model, equally on all three new splits. This deliberately injects a weak fixed literal into pointer states. It tests sensitivity to leakage and removes the exact clean zero shortcut. It is a stress test. It is neither evidence of a natural quantization channel nor a replication of the clean benchmark.
3. Fit D's estimator on C calibration trajectories only. All ridges are 1% of mean diagonal with a \(10^{-12}\) floor on that mean. Compare fixed A2, B4 and C4, then C policies with margin, negative squared logit update, trace-matched isotropic innovation covariance, conjugation of the covariance by a random permutation, shuffled late-minus-early residuals, and the primary negative posterior risk. Null RNG seed 411. Fit each adaptive threshold separately on validation. Evaluate score quantiles 0,1,…,100% and an always-deep fallback. Choose the first threshold with NLL ≤1.005× C4. Exit when score ≥ threshold. Never use a true hop count or future state at dispatch.
4. Nine rotating paired rounds of 2,048 single-query histories per arm. Use [two static graphs](../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src/dispatch.py), the original four-byte host flag and the original C++ dispatcher. Include decision, synchronization, copies and suffix work. Require direct agreement on 16 warmup queries per arm and zero repeat changes to flags or outputs.
5. **PASS requires every seed.** B4 must beat A2 by ≥10 pp overall and ≥25 pp on hard queries. The primary must beat A2 in accuracy and NLL, stay within 1 pp and 2% NLL of **both** B4 and C4, and achieve ≥1.25× throughput and tok/J versus both. Against margin require no loss in accuracy, NLL, throughput or tok/J and either ≥0.5% lower NLL or ≥2% higher throughput. Against **each** update, isotropic, permutation and scrambled control require strictly lower NLL, no accuracy loss, latency ≤1.02× and tok/J ≥0.98×. A tie in quality with the scrambled estimator fails specificity.

**SOP-27 why-peel.** Need useful skipped work → enough safe early queries → risk predicts which queries → late information is valuable in this distribution. Failure of B4 versus A2 invalidates the depth premise here. A strong B4 with weak C4 implicates shared supervision. An isotropic tie rejects the need for colored precision. A margin tie rejects incremental utility. Quality without throughput or energy points to decision overhead or too few exits. A pass identifies conditional value on this controlled leakage task. It cannot establish convergence, natural-language generalization or independent loop noise.

## 5 · Scope of the result

The transferable tools are established affine estimation, reduced-rank regression, nuisance subtraction and conditional risk estimation. The proposed contribution is the specific paired intervention and falsification design. The only verified joint improvements in this work are synthetic. Until a guarded run clears every applicable gate, retain the original deployment.
