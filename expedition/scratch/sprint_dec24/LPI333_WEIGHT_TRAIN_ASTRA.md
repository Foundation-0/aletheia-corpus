# LPI-333 | Can an offline checkpoint teach a smaller model?

**Independent Stage 1 · 24 December 2026 · CPU · USD 0.00 cloud spend**

**Decision.** Kill raw next-weight prediction as a standalone route to language competence from one donor. Keep a narrow test of transferring a *specified change* between models. In the exact probe the same two-unit slice scores **0.052 versus 53.650** for the whole projected block on one task, then **0.998 versus 0.248** on another. Lower is better and doing nothing scores 1. Both tasks have identical weights and global anchors. With the right task bridge, the whole block is exact on both. The resource that changes the answer is knowledge of which states the task visits.

No evidence here establishes superiority over text training or logit distillation. No new general architecture is established. The single follow-up worth funding at CPU scale is a **paired donor change, tested one block at a time for stability across plausible bridges, with permission to abstain**. Use output matching first. The Jacobian term failed its incremental test. With one unannotated giant and no other task information, stop at diagnostics.

## 1. What is and is not identifiable

I use the requested Laws 2–5 as checks on assumptions, falsification, priority and transfer of an actual mathematical object. N0 denotes established ingredients, N1 a proposed combination or test, N2 a stronger novelty claim requiring evidence. T4 below means a quantified impossibility under stated observations or capacity. A bad implementation, unidentified basis or failed proxy does not establish one.

### The information boundary

Given the complete checkpoint, architecture, tokenizer, numerical conventions, mask and decoding rule, the teacher defines a function. Being unable to afford its execution is a resource constraint. It does **not** follow that the function is absent from its weights. Given just one tensor, both its upstream distribution and downstream use can vary. Even the full function leaves the user's utility distribution unspecified.

* For training corpus $D$, finite checkpoint $W$, side information $C$ and student $S=f(W,C,\xi)$ with independent randomness, $I(D;S\mid C)\le I(D;W\mid C)\le H(W\mid C)$. A $b$-bit student has at most $2^b$ codes. If an admissible family contains more than $2^b$ functions separated by more than $2\epsilon$ in a common metric, some member must incur error above $\epsilon$ by pigeonhole and triangle inequality. This rules out universal lossless compression under that packing, with no lower bound for a particular redundant giant. A pretrained recipient, a selected mask, paired base or task prompts all count as side information. A choice of $k$ out of $m$ units can itself communicate up to $\log_2 {m\choose k}$ bits.
* For row inputs, $\Sigma=\mathbb E[x^\top x]$ is the uncentered second moment. For $y=xW$ the **exact** squared output error is
  $$L(\widehat W)=\operatorname{tr}[(W-\widehat W)^\top\Sigma(W-\widehat W)]=\|\Sigma^{1/2}(W-\widehat W)\|_F^2.$$
  Expand the square and take expectation. For unit $u\in\ker\Sigma$, $x u=0$ almost surely, hence $W+cuv^\top$ is indistinguishable on support even as its norm diverges for $v\ne0$. On an eigenvector of eigenvalue $\lambda$ the cost is $c^2\lambda\|v\|^2$. The null space belongs to the **linear span** of the support. A low-dimensional curved manifold can span all coordinates. Downstream linear reads $B$ replace the error by $\|\Sigma^{1/2}\Delta W B\|^2_F$. Nonlinear gates generally require more than second moments.
* **T4 witness for missing task support.** Observe $W=I_2$ in two worlds with $\Sigma=e_i e_i^\top$, $i=1,2$. Each known world permits zero error with rank one. Any common rank-one answer $A$ has worst loss at least $\|I-A\|_F^2/2\ge1/2$, attained by projecting onto $(1,1)/\sqrt2$. Randomization cannot improve this bound in expectation. Identical observations preclude a uniformly optimal rank-one choice even with unlimited compute. For two different desired outputs $y_\pm$ at the same observable input, the mean of their squared errors is $\|\hat y-(y_++y_-)/2\|^2+\|y_+-y_-\|^2/4$. The probe instantiates this collision after the small representation drops a coordinate.
* **T4 rank floor.** For rank at most $r$, the best $L$ equals $\sum_{j>r}\sigma_j^2(\Sigma^{1/2}W)$. Every weighted candidate has rank at most $r$. The truncated SVD is attainable by lifting with $(\Sigma^{1/2})^+$ because its columns are in the support. A rank-$r$ slice costs at most $r(d_{\rm in}+d_{\rm out})$ factor entries with $r^2$ gauge redundancy at full factor rank. It fits exactly only if the relevant rank and input/output supports survive compression. This is a linear or fixed-gate local result. A multi-block nonlinear student need not obey a single matrix's rank floor.

### Exact symmetries and what survives

Use row features and absorb affine biases only where explicitly allowed. These are sufficient transformations under the stated architectures, not a claim to exhaust degeneracies. See [Transformer-NFN](https://arxiv.org/abs/2410.04209), [attention with positional encodings](https://arxiv.org/abs/2606.17830) and [SliceGPT](https://arxiv.org/abs/2401.15024).

| Object | Exact transformation | Limits and transferable object |
|---|---|---|
| MLP | $A\to A\Pi,\ B\to\Pi^\top B$ in $\phi(xA)B$, with bias permuted. ReLU also permits matched positive scaling. | For gated MLPs permute both branches together and undo on down projection. SwiGLU's linear branch permits compensated scaling. A general rotation through GELU/SiLU is invalid. |
| Residual stream | $x\to xR,\ E\to ER,\ U\to R^\top U$ for orthogonal $R$. Conjugate residual maps, precompose reads with $R^\top$, postcompose writes with $R$. | Identity skips tie bases across layers. Independent $R_l$ require skip $R_l^\top R_{l+1}$ or explicit adapters. RMS normalization without gain commutes. Fold gains into adjacent linear maps when legal. LayerNorm centering requires preserving the mean line, and learned diagonal gains, biases, tying and fixed position terms must remain representable. Unrestricted per-layer $GL(d)$ is false. |
| Vanilla head | $Q\to QA,\ K\to KA^{-\top},\ V\to VB,\ O\to B^{-1}O$ for invertible head-space $A,B$. Permute head blocks with output rows. | Substitution cancels both factors in $QK^\top,VO$. GQA shares constraints within a KV group. For RoPE the score contains $Q R_iR_j^\top K^\top$, so $A$ must commute with every relevant relative rotation for this cancellation. QK normalization further limits admissible maps. Include scaling, biases, masks, softmax and routing. |
| Low-rank edit | $L H\to (LC)(C^{-1}H)$ for invertible $C$. | Compare products or induced behaviors. Compute the difference of products including cross terms. An independently gauged checkpoint difference is generally meaningless. |

The [QK and OV analysis](https://www.transformer-circuits.pub/2021/framework/index.html) removes internal gauge but retains residual coordinates. For vanilla attention a head contributes $\operatorname{softmax}(XQK^\top X^\top/\sqrt{d_h}+\text{mask})XVO$. An OV transplant without matching routing may write the right thing to the wrong token. A sparse feature circuit requires a dictionary, gates, read/write paths and an intervention metric. [Sparse Feature Circuits](https://arxiv.org/abs/2403.19647) illustrates the extra work of causal localization. Weight magnitude alone certifies none of this.

**Quantifying gauge loss.** For fixed $W$ and independent Haar orthogonal left and right bases, $\mathbb E\|U^\top WV-W\|_F^2=2\|W\|_F^2$ since the cross term vanishes. Under a shared conjugation the mean conjugate commutes with all rotations and equals $(\operatorname{tr}W/d)I$, giving $2(\|W\|_F^2-(\operatorname{tr}W)^2/d)$. For independent random input/output projections onto $s$ of $d$ dimensions the expected retained squared Frobenius fraction is $(s/d)^2$ by $\mathbb E\Pi=(s/d)I$ twice. This fraction is **not** the law for a shared projection, nor a language accuracy prediction. For fixed projectors and rank-one $ab^\top$ the fraction is precisely $\|\Pi_i a\|^2\|\Pi_o b\|^2/(\|a\|^2\|b\|^2)$. A selected unit can still lose everything.

### Whole versus selected, with the objective fixed

Let $S$ be the desired small-coordinate contribution, $A$ the transported selection, $N$ the transported remainder, $D=A-S$ and $\langle X,Y\rangle_\Sigma=\operatorname{tr}(X^\top\Sigma Y)$. Then
$$L_{\rm whole}-L_{\rm slice}=\|N\|_\Sigma^2+2\langle D,N\rangle_\Sigma.$$
A perfect selection pays exactly the remainder energy if it is put back. Negative cross terms can reverse the ordering. If the actual target includes $N$, omitting it can be the entire error. Defining fidelity SNR as $\|S\|_\Sigma^2/L$, its gain from slicing is $L_{\rm whole}/L_{\rm slice}$ when defined. For orthogonal retained signal, omitted useful energy $b^2$ and unrelated retained noise $n^2$, the two losses are $b^2$ for the pure subset and $n^2$ for the whole containing all useful signal. No distribution-free advantage follows from sparsity. For nonlinear models the same identity holds on **output differences**, not on summed weights across changed gates.

For $k$ desired, equal-energy mutually orthogonal atoms and $m-k$ equal-energy orthogonal nuisances, the whole signal-to-nuisance ratio is $k/(m-k)$. A selector retaining $t$ desired and $f$ nuisances has internal ratio $t/f$ but fidelity loss $(k-t+f)$ energy units. A random size-$k$ subset retains $k^2/m$ desired atoms in expectation. A *known* task vector, rank-$r$ update or causally localized circuit changes that selection problem. An unrestricted algorithm with all weights and the same metadata can always imitate slicing. Slicing helps constrained estimators and resource budgets, never adds information by deletion alone.

## 2. Four offline regimes and the closest prior art

### 1 · Raw weight tokens — KILL as the sole objective

Stream quantized scalars, tensor patches or learned codes with layer/role positions. Train next-code likelihood or masked reconstruction. That gives a weight distribution, compressor or initialization prior. No loss term says how to decode those codes into a smaller network that behaves correctly on text. A single checkpoint supplies correlated patches and one training lineage, not billions of independent examples of task transfer. Randomly splitting neighboring patches leaks identity. Hold out entire model families for any meta-learning claim. One token per scalar is 70–671 billion sequence elements before repetition. A tokenizer can reduce this cost at a distortion price.

[SANE](https://arxiv.org/abs/2406.09997) already processes sequences of weight subsets. [IGPG](https://arxiv.org/abs/2504.02012) conditions autoregressive parameter generation on instructions and architecture using a learned codebook and multiple vision models. Neither establishes one-donor language distillation. A learned compiler with a suitable prior is possible. The prefix regression below tests one unaligned estimator, **not** an autoregressive model.

### 2 · Shared-vocabulary operator transport — PARTIAL

Match real token identities, formatting and special-token policy. With $E_s\in\mathbb R^{V\times s}, E_b\in\mathbb R^{V\times d}$ the minimum-norm least-squares lift is $P=E_s^+E_b$, so $x_sP$ predicts a big row. The unexplained table is $R_E=(I-E_sE_s^+)E_b$. It vanishes exactly when the columns of $E_b$ lie in the span of $E_s$. A full-rank $E_b$ with $d>s$ precludes this. Under orthogonal changes $U,V_b$ the pseudoinverse gives $P'=U^\top P V_b$, cancelling an exact gauge. It cannot establish semantic equivalence of independently trained layers. Inspect spectrum, held-out token fit and strata against shuffled anchors. Cross-fit or ridge-regularize ill-conditioned tables. No $V\times V$ projector need be formed.

* For **bilinear scores** use $P M_b P^\top$ by substitution. For **state transport** with row lift $P_l$ and decoder $D_{l+1}$ use $P_l M_b D_{l+1}$. The least-squares return is $P_{l+1}^+$, equal to the transpose for orthonormal rows. Otherwise the transpose can corrupt even the identity. Add the student skip separately. With fixed full-row-rank $P$, exact closure requires $PM_b(I-P^+P)=0$ for a linear map on the entire lifted subspace. Restricted support or downstream invisibility weakens that requirement. For nonlinear blocks check $F_b(xP_l)\approx F_s(x)P_{l+1}$ on the relevant states.
* If the ideal bilinear lift is $T$ and $P=T+H$, expand to get $\|PMP^\top-TMT^\top\|_F\le(2\|T\|_2\|H\|_2+\|H\|_2^2)\|M\|_F$. Thus a tiny tilt can activate large nominally null components. For two layers the lost term with orthonormal rows is $PM_1(I-P^\top P)M_2P^\top$. Local fidelity need not compose. Local defects $\epsilon_l$ on reached states accumulate at most as $\sum_l\epsilon_l\prod_{j>l}L_j$ under downstream Lipschitz bounds $L_j$, by the triangle inequality.
* For $M=AB^\top$, transport $(PA)(PB)^\top$ directly. Rank cannot exceed $\min(s,r)$ and neither factor may lose rank if rank $r$ is to survive. Do not project all rectangular MLP weights as square matrices. Treat their shared neuron index consistently. Apply the same care to head dimensions, RoPE, GQA and depth pairing. A task vector $\Delta W=W_{\rm tuned}-W_{\rm base}$ cancels a shared background only when paired in a common gauge. It can be full rank and entangle several skills. A LoRA constrains the rank of an update, without certifying that the selected directions matter on the recipient.

[Cross-LoRA](https://arxiv.org/abs/2508.05232) already aligns adapter subspaces from base weights without task data. [Theseus](https://arxiv.org/abs/2602.12952) matches task effects on observed activations, and [Transport and Merge](https://arxiv.org/abs/2602.05495) uses activation-based optimal transport. [Low-Rank Clone](https://arxiv.org/abs/2505.12781) combines projection and teacher activation cloning with substantial token training. A credible rival is [small-ratio prefix blending](https://arxiv.org/abs/2607.18026), which sometimes improves an existing recipient. [TAP](https://arxiv.org/abs/2608.13596) uses donor activation statistics to select a subnetwork. These results rule out broad claims of novelty or categorical failure of all unaligned merging.

### 3 · One resident donor block — CONDITIONAL

Use independently generated synthetic $z_l$ or a **frozen student's** saved layer inputs. The latter costs student inference and depends on the chosen data. Lift, run only the selected donor branch $f_l$, return $f_l(z_lP_l)D_l$ and optionally directional derivatives $vP_l J_{f_l}D_l$. Match local outputs and JVPs with a compact branch. Never feed a donor output, KV state or updated donor hidden state to the next donor block. Sequential offload that does so is still a full forward. Computing a local teacher branch is execution even when no text is supplied. Strict weight algebra and data-free local distillation should be reported separately.

For linear $f$, exact unconstrained regression on full-rank probes just returns $PMD$, and Jacobians duplicate it. Added value requires compression, nonlinearity, mismatch or regularization. Proxy inputs can cross the wrong gate or expert boundary, and matching their Jacobians can reinforce that error. A one-token attention probe makes softmax trivial and cannot test QK. Use sequences, causal masks and positions when testing attention. [BRECQ](https://arxiv.org/abs/2102.05426), [Wanda](https://arxiv.org/abs/2306.11695), [layer-wise data-free compression](https://arxiv.org/abs/2011.09058) and [Jacobian matching](https://arxiv.org/abs/1803.00443) establish major pieces. The open question concerns proxy validity without donor trajectories.

**Memory and I/O.** A BF16-equivalent complete sweep reads roughly 140 GB or 1.342 TB for 70B or 671B parameters. The [Llama-3.1-70B configuration](https://huggingface.co/NousResearch/Meta-Llama-3.1-70B/blob/main/config.json) gives $2(2\cdot8192^2+2\cdot8192\cdot1024+3\cdot8192\cdot28672)=1,711,276,032$ bytes for one block's main matrices before working storage. In contrast the [DeepSeek-V3 config](https://huggingface.co/deepseek-ai/DeepSeek-V3/blob/main/config.json) and [technical report](https://arxiv.org/abs/2412.19437) imply $256\cdot3\cdot7168\cdot2048\cdot2=21$ GiB for the routed experts of **one** MoE layer in BF16 alone, 84 MiB per expert. Stored quantization changes bytes. Active parameter counts do not bound total reads. File shards do not coincide with layers. Use indexed tensor ranges, tiled embeddings, factorized projections, router-first expert selection on proxies and bounded accumulators. Report missing routes. A 2 GB cap requires sub-layer streaming and a separate budget for scratch, decoding and student state. A paired change may require two reads. No giant was downloaded or benchmarked.

### 4 · Equivariant metanetworks and grafting — CONDITIONAL / DEFER

[DWSNets](https://proceedings.mlr.press/v202/navon23a.html), [NFNs](https://arxiv.org/abs/2302.14040), [Graph Metanetworks](https://arxiv.org/abs/2312.04501) and [Transformer-NFN](https://arxiv.org/abs/2410.04209) establish symmetry-aware weight processing. A feasible variant summarizes local heads or adapter factors, passes messages over block types and emits a small update. A graph node or high-dimensional embedding per giant scalar is expensive. Equivariance removes known nuisance degrees of freedom. It supplies neither task labels nor a population of successful transfers. Defer training a hypernetwork until there is a multi-lineage benchmark and a simpler baseline to beat.

For grafting, transplant a coherent change and its interfaces. Measure recipient necessity by ablation and sufficiency by add-back against shuffled edits. [DFA](https://arxiv.org/abs/2604.24302) transfers circuit importance using a learned faithfulness objective, in the small-to-large direction. That differs from installing weights. I could verify a [NeuralSplice project](https://www.joshuawarren.com/blog/neuralsplice-1-0/) for cross-engine inference, but could not substantiate a same-named published functional-transplant algorithm. I use the question's term descriptively only. The recent preprints above report their authors' findings and were not independently replicated here.

## 3. Exact Stage 1

[Probe source](lpi333_stage1_probe/probe.py) · [exact per-seed results](lpi333_stage1_probe/probe.normal.log) · [cache evidence](lpi333_stage1_probe/cache_check.normal.log)

**Fixture and separation of information.** All arithmetic uses integers and `fractions.Fraction`. No floats, optimizer tolerances, NumPy or accelerator libraries. Seeds 3330–3337 vary weights and gauges. Three residual layers have $d_b=8$, $d_s=4$, each with six additive ReLU units
$$F(x)=x+\sum_j [xa_j]_+ b_j^\top=x+\sum_j 1_{xa_j>0}\,x M_j,\qquad M_j=a_j b_j^\top.$$
Two useful units write across features with coefficient $1/2$. Two weak, active background units write random outputs scaled by $1/12$ times a direction. Two strong units read $\pm(x_4-x_5)$ plus random components on axes 6–8 and write four times a random direction. Every write is confined to axes 1–3 in canonical coordinates. The weights are mixed across coordinates by three rounds of signed rational Givens rotations and a shuffle. Each layer also permutes hidden units and rescales ReLU pairs reciprocally. This models real symmetry types with deliberately planted scales. It is a toy residual MLP, with no claims about empirical LLM spectra, attention, language or independent pretraining. See `probe.py` lines 75–159.

**Two worlds, one checkpoint.** Each of 16 sign vectors $x$ has six big embedding partners before rotation,
$$(x,t x_4,u x_1x_2,u x_2x_3,u x_1x_3),\qquad t=\pm1,\ u\in\{-1,0,1\}.$$
The global least-squares map is exactly $P=[I_4\;0]R$ by cancellation. On the two evaluation manifolds $u=0$ with fixed $t$, the task-conditioned lift $P_t$ adds $t$ times row 5 of $R$ to row 4 of $P$. It uses a privileged stratum label. Writes leave $x_4,\ldots,x_8$ invariant. Substitution therefore gives the exact small reference $a'_j=(a_{j,1:3},a_{j,4}+t a_{j,5})$, $b'_j=b_{j,1:4}$ at every depth by induction. On $+$ the strong pair is silent, on $-$ it reads $\pm 2x_4$. The global map exposes $\pm x_4$ in both. Although $P_t$ is non-isometric, the transpose returns every branch write correctly because these writes avoid coordinate 4. The skip is external. The oracle in lines 261–276 uses canonical coefficients only for scoring. The evaluator rejects a large-width rollout.

**Methods.** `train_block` constructs just the current teacher shard and discards it before the next. The raw model takes the leading four input/output coordinates, the exact minimizer of unweighted squared regression against zero-padded student factors with fixed index correspondence. Each anchored unit uses $(Pa_j,Pb_j)$, checking the outer product equals $PM_jP^\top$ with the gate retained. Whole uses all six, including the projected noise. Norm-2 keeps the two largest projected outer-product norms. Slice uses the donor units whose output weights changed from a synthetic, exactly aligned base. That base has one-fifth the two planted outgoing vectors and identical other weights. **This reveals support by design.** It is a favorable test of an identified slice, not automatic discovery. The original donor factors are transplanted. Random maps come from independent rotations of the same construction with the same row singular values as global $P$. Scrambling cyclically relabels the first three write coordinates, preserving each selected norm and rank.

**Local fitting.** At each layer independently use all 16 sign vectors, reused as synthetic calibration states, with no hidden trajectory. Compute $f(xP)P^\top$ and $P J_f(xP)P^\top$ for the residual branch, and check exact agreement with direct projected features. For identically zero projected rays the composed derivative is zero. Nonconstant rays at a calibration kink are rejected. Enumerate the 15 candidate pairs, skip singular designs and solve exact multivariate least squares for two output vectors. Stack either ReLU responses alone or responses plus their four partial derivatives at equal per-entry weight. No gradient passes through other layers. This oracle-quality search over a tiny dictionary would need approximation at scale. See lines 160–260.

**Metric.** Compose only small blocks on the disjoint grid $\{-3,-2,2,3\}^4$ of 256 points. Report the arithmetic mean over seeds of $\sum_x\|\hat F(x)-F_*(x)\|^2/\sum_x\|x-F_*(x)\|^2$, rounded here. Denominators differ between worlds. This measures recovery of the residual update. Identity scores 1. The grid changes magnitudes and ratios but shares sign patterns with calibration. Positive homogeneity makes this an easy generalization test. The 256 points are not independent training runs.

| Per-layer estimator | Units | $+$ silent pair | $-$ active pair |
|---|---:|---:|---:|
| Raw unaligned regression | 6 | 532.167 | 4.20197 |
| Raw, known support | 2 | 1.23870 | 0.99804 |
| Random map, whole | 6 | 275.557 | 2.16170 |
| Random map, known support | 2 | 1.17319 | 1.00329 |
| Anchored, scrambled writes | 2 | 1.39162 | 0.99933 |
| Global anchored whole | 6 | 53.6501 | **0.24798** |
| Global projected norm-2 | 2 | 51.2482 | 0.30141 |
| Global paired-support slice | 2 | **0.05197** | 0.99784 |
| Global local fit, outputs | 2 | 51.0314 | 0.30140 |
| Global local fit, outputs + Jacobian | 2 | 51.1327 | 0.30147 |
| Correct stratum, whole | 6 | **0** | **0** |
| Correct stratum, norm-2 | 2 | 0.05197 | 0.08552 |
| Correct stratum, outputs | 2 | **0.02389** | **0.08460** |
| Correct stratum, outputs + Jacobian | 2 | 0.02706 | 0.08520 |
| Wrong stratum, whole | 6 | 212.292 | 0.99910 |

The slice beats global whole **8/8** on $+$ and **0/8** on $-$. On $+$ their ranges are 0.03053–0.06915 and 39.443–78.232. The ratio of their *mean* errors is about 1,032. This is an engineered null-leakage result. The corrected whole needs no learning. At equal two-unit budget the correct-stratum output fit beats its norm baseline 8/8 and 6/8 respectively, but on $-$ the mean gain is only about 1%. Adding Jacobians beats output-only on 0/8 and 2/8. No general statistical inference from these seeds.

**Sensitivity.** On $+$ replace $P_+$ by $(1-\eta)P_++\eta P$. For $\eta=0,1/64,1/16,1/4,1$ whole error is **0, 0.01390, 0.22129, 3.47644, 53.6501**. Whole beats slice on all eight seeds at $1/64$ and loses on all eight at $1/16$. This isolates a bridge error with fixed donor and target. R4 parity verifies computation, not external validity.

### A deliberately adversarial follow-up

After seeing the primary run I tried a single-donor screen, with no tag or paired base. For each incoming vector $a$, retain positive
$$s(a,b)=(\|E_sPa\|^2-\|(E_b-E_sP)a\|^2)\|Pb\|^2.$$
Rank by this score. The top two reproduce the paired-slice errors. Keeping all four positives gives **0** on $+$ and **0.99910** on $-$. Fitting two outputs to the screened donor gives **0.02389** and **0.99846**. These are exploratory results. A strong weight with high embedding residual can be essential away from the anchor rows.

On eight fresh seeds 4330–4337, add $\lambda e_6$ to each useful incoming vector before rotating. This leaves both tasks, the global projected bank and the target function unchanged. The simpler geometric screen substitutes $2\|Pa\|^2-\|a\|^2$ for the parenthesis. The table counts recovered useful units out of $8\cdot3\cdot2=48$ and gives mean $+$ error.

| $\lambda$ | Embedding screen | Geometric screen |
|---:|---:|---:|
| 0 or 1 | 48/48 · 0.04317 | 48/48 · 0.04317 |
| 5/4 | 48/48 · 0.04317 | 0/48 · 0.98160 |
| 2 | 0/48 · 0.98160 | 0/48 · 0.98160 |

Lines 201–215 and 303–335 implement the screen and perturbation. The useful ray has squared norm $5/4$ before perturbation. Up to common positive factors the two scores become $5/4-(2/3)\lambda^2$ and $5/4-\lambda^2$ since $\mathbb E[u^2]=2/3$. The intermediate win follows from that chosen variance. Both fail the invariance test. **Kill the standalone selector.** The exact obstruction is the missing support information. The particular threshold failure is avoidable.

## 4. Local cache finding

[Read-only check](lpi333_stage1_probe/cache_check.py) targeted the four official `Qwen/Qwen2.5-*` snapshots below in `~/.cache/huggingface/hub/`. All have byte-identical `tokenizer.json`, `merges.txt` and `vocab.json`. There are **151,643 base + 22 added = 151,665 contiguous IDs**, versus **151,936** BF16 embedding rows. Exclude the 271 extra rows and special tokens from anchor fitting. Tokenizer JSON SHA-256 is `c0382117ea329cdf097041132f6d735924b697924d6f6fc3945713e96ce87539`. Base tokenizer configs match one another. Instruct differs, including EOS 151645 versus 151643 in model config. Use one explicit prompt serialization and separate stop rules.

| Qwen2.5 | Snapshot prefix | Width | Blocks | Q / KV heads | Shards | Tensor headers |
|---|---|---:|---:|---:|---:|---:|
| 0.5B | `060db6499f32` | 896 | 24 | 14 / 2 | 1 | 290 |
| 1.5B | `8faed761d45a` | 1536 | 28 | 12 / 2 | 1 | 338 |
| 1.5B-Instruct | `989aa7980e4c` | 1536 | 28 | 12 / 2 | 1 | 338 |
| 3B | `3aab1f1954e9` | 2048 | 36 | 16 / 2 | 2 | 434 |

All four declare tied embeddings. The audit verified metadata, file lengths against tensor offsets, index membership where present, the embedding shape and presence of seven main matrices per layer. It did **not** read weight payloads, validate their checksums, measure embedding fit or establish common hidden semantics. The cache supports an immediate follow-up. The most informative pair is **1.5B-Instruct minus 1.5B base → 0.5B base**. The 3B base is another width control, not an identified instruction delta. Same shapes and tokenizer do not establish a clean single-task intervention or an exact shared gauge.

## 5. Decision rules and one proposed next test

These are decision thresholds for this investigation, not universal constants or a preregistration. The screen and stress test were exploratory. No Stage 2 result is claimed.

| Path | Stage-1 decision and reason |
|---|---|
| Autoregressive weights alone, raw prefix replacement | **KILL** for this objective. No task decoder for the former. The latter loses to identity on both tasks in every run. Keep tiny-ratio interpolation as a control. |
| Global whole transport | **KILL** as a default replacement. **Conditional** as a baseline or on verified invariant subspaces. It wins the active world and loses the silent world. |
| Identified slice | **PARTIAL**. Require at least 7/8 wins over whole, norm-2, identity, random-2 and scramble-2 separately, and mean NMSE below 0.10 on the designated task. Passes on $+$ only. The hidden support label is valuable. |
| Single-donor embedding screen | **KILL** as a task locator. Require at least 90% support recovery under every null perturbation. Observed 0% at the largest shift. |
| Local output fit | **CONDITIONAL**. Global proxy fails. With true stratum require ≥10% mean improvement over matched norm-2 and ≥7/8 wins. Passes only on $+$. |
| Extra Jacobians | **KILL** by default. Require ≥10% reduction over outputs alone and ≥7/8 wins in both matched strata. Neither passes. |
| Meta-learner | **DEFER** until one can test held-out lineages against direct transfer and amortize training. No N2 claim. |

### Highest expected value · N1 protocol hypothesis

**Transfer only the part of a paired block change that agrees across independently fitted bridges.** The candidate contribution is a falsifiable acceptance rule under the no-trajectory constraint. Projection, local regression, task vectors, stability tests and low-rank adapters individually have precedent. I found no basis for claiming a new architecture or first use of this combination.

1. **Lock the task and interfaces.** Use mechanically scored instruction constraints such as exact-format or extraction compliance, plus ordinary completion retention. Keep evaluation prompts sealed. Fix normalized-depth pairs before scoring, starting with MLP branches to avoid head-layout conflation. Use a common lift from the donor base for both versions. Check embedding and block correspondence before subtraction. If they are independently gauged, stop. The base/Instruct difference mixes many changes and is an imperfect proxy for the desired skill.
2. **Construct independently perturbed views.** Split non-special vocabulary rows by token class and hash with disjoint fit and validation partitions. Fit several regularized lifts and returns using streamed sufficient statistics. Measure held-out reconstruction against shuffled IDs and a mean-only predictor. Include subspace-constrained polar maps and regularized duals. A transpose-only variant is a control. Preserve student skips. In the strict data-free arm, synthesize probes from held-out-for-fit anchor mixtures with norm and sequence-length sweeps. In a separately priced arm use frozen student states from unlabeled sequences. Neither arm propagates donor states. Distinguish proxy agreement from evidence about the unknown teacher distribution.
3. **Use a difference target.** For branch $l$ and view $j$, compute
   $$Y_{lj}(Z)=[f^{\rm tuned}_l(ZP_j)-f^{\rm base}_l(ZP_j)]D_j.$$
   Stream one branch version at a time and buffer only small projected responses. Include the corresponding input normalization. Fit a rank-8 student residual adapter to the mean change on training views. For example minimize $\sum_j\|ZAB-Y_{lj}\|_F^2$ with $A$ of width eight. For a linear branch this collapses to reduced-rank regression. Compute disagreement $v_l=\sum_j\|Y_{lj}-\bar Y_l\|_F^2/\sum_j\|Y_{lj}\|_F^2$ on unseen probes. Reject zero energy. A constant variance penalty alone cannot change the minimizer. Use disagreement to **reject** the branch. A stable spurious change can still pass.
4. **Hard Stage-2 entry gate.** Require positive held-out anchor $R^2$ and at least 0.05 absolute advantage over shuffled IDs on each of three splits, $v_l\le0.25$, and held-out adapter NMSE ≤0.5 relative to predicting zero with ≥20% improvement over direct rank-8 projected change. Require at least two accepted branches under a technical ceiling of four, and kill if a randomized token map or mismatched donor layers pass comparably often. No threshold tuning on final prompts. These gates authorize a small recipient-only experiment, not a giant sweep.
5. **Behavioral gate.** Compare unchanged student, tiny-ratio prefix mixing, global whole or whole-delta compression, direct slice, geometry-only filter, random and scrambled edits, no-rejection fit, and text-only rank-8 training. Match deployed adapter count, validation choices and total compute, and separately report bytes read, peak resident memory, teacher calls, student tokens, labels and wall time. Test at least 1,000 held-out instructions clustered by template and a separate general-text set over three fixed splits. Require ≥3 percentage points over the strongest eligible baseline, a paired template-bootstrap 95% lower bound above zero, positive gain on every split and ≤1% relative general-text perplexity degradation. Remove the edit and demand loss of the gain. Kill on failure or if shuffling reproduces it.
6. **KD claim gate.** If no comparable teacher logits already exist, record logit KD as unavailable. Do not run a full giant to create them. A superiority claim requires a separately authorized runnable surrogate or existing same-task teacher outputs, matched total budgets including teacher generation, and the same behavioral gate versus KD. A gain over the unchanged student alone establishes neither an economic nor a KD advantage.

**Bottom line.** A task-defined change plus a reliable interface can be useful even with no donor rollout. If the giant is a lone file and the task or bridge is unidentified, the right answer is to abstain. The exact positive example demonstrates feasibility under favorable structure. The reversed task and null perturbation set the limits.

## 6. Reproduction and integrity

From `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi333_stage1_probe/` run `./verify.sh` and `sha256sum -c SHA256SUMS`. The runner regenerates logs and the manifest. Compare against the fixed hashes below. The probe is independently runnable via `python3 -I -B probe.py`. The cache audit requires the named snapshots and has no download fallback.

CPython 3.14.8, standard library only. Both programs passed `-I -B`, `-I -O -B` and `-I -B -W error`. AST scan found zero bare assertions. `cmp` found identical stdout within each triplet. The probe rejected eight planted faults covering QK, OV, singular anchor, false null, wrong derivative, transpose as inverse, rank-deficient fit and large rollout. These checks concern the harness and identities. Failing research hypotheses are recorded separately. No local GPU, cloud job or teacher text forward was used.

[SHA256SUMS](lpi333_stage1_probe/SHA256SUMS) covers every created script and log.

```text
453469d53c1abb85c744c23008a86c452cd18921742c0514a001eb07e24f9178  verify.sh
5044f2d908a178fa67e311bf78eeabdb863252e0a80c3a814a1c05d1bf8f4b1e  probe.py
1f4946991cb39307b79ed1b829f6689f7856cda7ab094cd1b64588d9baeb24ad  cache_check.py
77f941a333813feeb8ecc79277a341ad4e7c15f87e201cae2837e871dba3a31a  probe.normal.log
77f941a333813feeb8ecc79277a341ad4e7c15f87e201cae2837e871dba3a31a  probe.optimized.log
77f941a333813feeb8ecc79277a341ad4e7c15f87e201cae2837e871dba3a31a  probe.strict.log
8e94d5bef35b6a2f5e0405715a321ef0b351da1aacefb2f0dad6070b4b2b0f28  cache_check.normal.log
8e94d5bef35b6a2f5e0405715a321ef0b351da1aacefb2f0dad6070b4b2b0f28  cache_check.optimized.log
8e94d5bef35b6a2f5e0405715a321ef0b351da1aacefb2f0dad6070b4b2b0f28  cache_check.strict.log
```
