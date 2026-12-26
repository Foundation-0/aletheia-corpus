# LPI-370 · Round 1 | Compile the next classifier from the prefix

**Decision. Test one primitive, Loom.** At a causal event, take several views of the committed prefix and turn them into the rows of a small classifier. Keep the rows live for the next few predictions. Each new byte supplies the classifier's input. Only the row construction iterates. The original bytes never pass through that iteration.

The bet is that **one expensive weight fetch can answer many distinct questions about the past, even when the future contains only one known next-step input**. At batch one the matrix batch is 16 historical views. No draft tokens, suffix rollout or L2 retention is required. The testable weakness is severe. A handful of exact addresses and fixed lags may be a poor substitute for semantic search. An equal-parameter Transformer gets about 3.35 times as many training bytes at the same matrix-work budget here.

[CPU reference and checks](./verify_genesis_round1.py) · [short receipt](./ASTRA_ROUND1_FINDINGS.md). CPU only, non-Claude, no GPU or Lean work. The three isolated executions agreed byte for byte. No GPU timing, corpus result, priority claim or demonstration of a Transformer-scale leap follows from these results.

## 1. Recheck the floor

I read the full [398-line analysis](./QWEN4_MOE_ANATOMY_AND_GENESIS.md) and [18-line summary](./FINDINGS.md). The following line numbers refer to the local [implementation](../../lpi296_cale_bookmark_core/modeling_qwen4_moe.py) and the dimensions to its [checkpoint config](../../lpi296_cale_bookmark_core/qwen4_config.json). The earlier report's line offsets drift in several places.

| Claim | Direct check and consequence |
|---|---|
| 30 GDN, 10 indexed layers | The list repeats three linear layers and one full layer ten times. L285–295 casts and normalizes, L342–343 solves two lower unit-triangular systems, L365–372 loops over chunks, L434–443 decays, applies the innovation, then reads. L559–561 defines the gates. L644–647 gates **before** the output projection. FP32 state alone is $30·32·128^2·4=62,914,560$ B. The rank bound applies to one matrix read. It gives no rank bound of 128 on the full network. |
| Indexed attention | L1211–1247 selects complete groups and adds the tail, L1345–1362 pools then scores all group keys in float. L1442–1490 gates the attention result. At 1,048,576 positions the ten BF16 index arrays hold $10·262144·128·2=671,088,640$ B and the KV arrays hold 21,474,836,480 B. A fused gather of 2,048 tokens per layer would read another 41,943,040 B. The eager fallback at L1377–1398 multiplies by **all** keys before masking. The 713 MB estimate assumes an efficient sparse path. Casting, top-k and masks can cost more. |
| Router | L718–723 does float softmax, top-k and conditional normalization, enabled by default in [configuration L164](../../lpi296_cale_bookmark_core/configuration_qwen4_moe.py#L164). With exact top-8 of 256, $Z\ge8/256=1/32$. On a fixed support the normalized output is exactly softmax of the selected logits, with Jacobian $\mathrm{diag}(w)-ww^\top$ of spectral norm at most $1/2$ by row sums. A probability-space amplification bound cannot establish a 100× logit gradient cliff. Support swaps at near ties are real. Damping by $Z+(1-Z)/4$ changes the total contribution to $4Z/(1+3Z)$, only $4/35$ at uniform initialization. That can starve the experts. L687–702 also shows why the Python fallback is a poor speed control. |
| PLE | L811–828 chooses prime sizes and pads to a multiple of 512. Sixteen sizes sum to 160,003,086. The real table has 20,480,458,752 elements, 40,960,917,504 BF16 bytes. The roughly 82 GB variant uses different defaults. L903–908 and L1006–1009 permit placement outside the normal map. Offload is conditional. The learned table costs capacity and scattered reads, roughly 4,096 payload B per token, far below a full-table sweep. L982–984 uses a scaled signed square root of a normalized dot product. |
| Residual and head | L1494–1522, L1555–1575, L1595 and L1665 give $81(2·8192·256+8192)+80·8192·4=343,023,616$ mixer parameters. Positive gates give no contraction certificate and also do not prove divergence. L2547 applies the untied 508,559,360-weight head. |

I retain the source's 55.518B total, 3.323B active and 1.04 F/B as **rounded reference estimates**. Its $7.056/6.817=1.0350594$ is a roofline input. Dividing by peak compute per peak bandwidth gives a ceiling under those assumptions. It cannot measure actual utilization. Dense training also has reduction depth, memory traffic and occupancy constraints. The useful 2017 criterion is absence of a nonlinear chain of length $T$.

## 2. Failure analysis

### QH-EQN

1. **Compression loses information unless another path carries it.** A map from $c$ arbitrary bytes to fewer than $8c$ bits has colliding inputs. Even a wide sum with sufficient bits can alias two orders. At prediction time the completed chunk containing a future letter is unavailable. Two strings beginning with the same spaces can require different next indentation or a different carry. If only old chunk state and the same local window are visible, both must receive identical logits. A fast local path, a precise historical address, or fresh computation must pay the difference. Hard targets demand an output distribution at every autoregressive step.
2. **Prefix consistency is stricter than masking.** The blueprint sets `b_bool[:, -1] = True`. A prefix ending on a low-probability token is processed differently on its own and inside a training window. A suffix mutation at fixed length misses this. Artificial EOS, packed-document state, padding and the speculative rollback of every cache also need a rule. No rule based on the future length of the current document is legal.
3. **The derivative trains a different decision.** Backpropagating through $b_tp_t$ and $1-p_t$ trains mixture strength and leakage conditional on today's packing. The hard inclusion decision has zero derivative almost everywhere. $p_t=.25$ everywhere gives zero budget loss and zero unforced boundaries at threshold .5. It also attenuates the encoder as $.75^n$ without emitting a chunk. A near-one value saturates the sigmoid. A rare pivotal boundary gives sparse credit, a score-function estimator carries long-horizon return variance, and a straight-through estimate is biased.
4. **The fixed point is uncertified.** The local Jacobian is $(1-\alpha-\gamma)I+\alpha\sqrt d\,D_{\tanh}J_\Phi/4$ including the input transforms in $J_\Phi$. At $d=64,\alpha=.5,\gamma=.1,\Phi(z)=z,z=0$, its scalar value is $1.4$. Tanh bounds output, and its derivative can equal one. Near-zero RMS, trained gains, attention coupling and the FFN aggravate this. Step-specific FiLM and relaxation can even change the map each iteration. Decreasing residuals on one orbit miss an expanding transverse direction, as with $\mathrm{diag}(.5,2)$ started on the first axis. The blueprint also downcasts its norms and router to float inside the FP64 run.
5. **Weight tying is a storage fact.** With changing chunk states, historical K/V generally differ at each of $K$ iterations. Cache each level, recompute it, or change the operator. At $K=C=4$, $KM/T=1$ cache-equivalent per matched layer and $KM^2/T^2=1/4$ work. Arbitrary early halting further needs a defined state for later readers. A 300 MB W8 core exceeds the 3080's 5,120 KB and H100's 50 MB L2 by wide margins. See [NVIDIA GA102 table](https://www.nvidia.com/content/dam/en-zz/Solutions/geforce/ampere/pdf/NVIDIA-ampere-GA102-GPU-Architecture-Whitepaper-V1.pdf#page=13) and [Hopper architecture](https://developer.nvidia.com/blog/?p=45555). Dividing both FLOPs and bytes by $C$ preserves their ratio. Packing via `.item()`, padded experts, per-loop launches and boundary p99 can erase the mean savings.

### WS-AMM

**Keep the algebra.** With a common prior decay at the *start* of a chunk and writes scaled by $\sqrt\beta$, set $G=\gamma I+KQK^\top=LL^\top$, $B=L^{-1}KQ$, $E=L^{-1}(V-KS)$. Then $Z=qB^\top$, so one of the proposed triangular solves is redundant. Leading Cholesky blocks give all causal outputs $qS+\mathrm{tril}(Z)E$. The trailing tokens cannot help an earlier query. A $\gamma$ estimated from the whole current chunk would invalidate that argument. Applying $\gamma$ at every incremental step would change the recurrence.

**Charge the work.** At $d_k=d_v=d$, a dense forward schedule uses five $Cd^2$ products ($KQ,KS,qS,B^\top E,B^\top B$), three $C^2d$ products ($G,Z,\mathrm{tril}(Z)E$), two triangular solves and a factorization. Leading work is $10Cd^2+8C^2d+C^3/3$, about 14.77 MF per head per 64 at $d=128$, before backward, ridge, state movement or tree construction. The small factor is cubic in $C$. There is no intrinsic $d^3$ step in the unanchored Woodbury update. A generic stationary ridge **does** change this. For $\delta=(1-\gamma)\lambda$,

$$Q'=(I+\delta\tilde Q)^{-1}\tilde Q,\qquad S'=(I+\delta\tilde Q)^{-1}\tilde S.$$

Adding a full-rank diagonal in precision space usually needs a dense factorization or equivalent structured work. Updating only $Q$ makes $S$ inconsistent with the unchanged right-hand side. An untouched direction with $\gamma=.1$ gains a factor ten in the inverse each chunk, enough to overflow unit FP32 scale in 39 chunks. Exact SPD of $G$ gives no protection against overflow, loss of symmetry or cancellation in $Q-B^\top B$. A square-root representation helps stability, with its own costs. Correlated keys still collide and least squares averages conflicting labels.

**Inter-chunk parallelism has a price.** The displayed solver chains $T/64$ priors. One can prefix-compose $(\gamma,K^\top K,K^\top V)$ on the primal sufficient statistics with affine composition, adding the ridge increment there. Independent starts then need dense solves or more state. A single-token recursive update avoids chunk latency yet moves two large states per head. The nominal 125.8 MB becomes roughly 251.7 MB read plus write combined if cold. Cholesky panels have dependent pivots, reductions, synchronization, FP32 accuracy constraints and triangular backward passes. Neither GPU turns the entire operation into dense BF16 MMAs.

**The tree trades exactness for bounded probes.** With scalar $q=1$, a parent covering keys $0,8$ and center 0 has bound 8, a tighter competing leaf at 7 has bound 7. Now give the first parent keys $-8,0$ with the same bound. Beam one discards the true best. Many overlapping cones force exact branch-and-bound to visit all leaves. In high dimension rare outliers loosen radii. A prototype must enclose descendants, and a key bound need not bound the usefulness of an SVD residual. Best rank four loses a fifth independent direction. Whitened innovations also need alignment with the original keys. SVD gradients near repeated singular values, causal partial nodes, parent rewrites, straight-through tree selection and training/serving mismatch all cost something. A 16-way contiguous node can be read cooperatively. Different beams, priorities and stopping depths cause scattered loads and potential warp divergence, especially at batch one. The quoted 0.41 MB is a budget for one traversal policy, without a recall guarantee. [CUDA's memory access guide](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#coalesced-access-to-global-memory) explains the transaction issue.

### SR-FNN

- A skew Cayley factor preserves the norm of its own vector. The derivative of input-dependent gating and the additive bulk remain. A low-rank factorization also needs a small solve unless precomputed. Bounded gates cannot bound an arbitrary down-projection or the slope of squared ReLU.
- $(WR^\top)(Rx)=Wx$ for orthogonal $R$ before rounding. Quantization breaks that equality. A fixed rotation of iid Gaussian initialization has the same law. Learned scales, outliers, clipping, optimizer moments, rare expert starvation and sub-bin updates decide training behavior. A WHT can spread a spike or concentrate a sign pattern. Rotating through diagonal gates changes the function. Training with FP32 master weights and fake W4 still pays for master weights, gradients, optimizer and usually dequantization. Hardware support for a packed format and actual kernel throughput must be checked per target.
- In the included 512-example teacher regression, both matrices start random and use per-32 max-absolute signed codes $-7,\ldots,7$. AdamW runs 100 updates with zero weight decay. The float MSE goes **0.693024 → 0.025556**. Detached-scale rounding gives gradient **0.000000** and **0.703671 → 0.703671**. Straight-through gives **0.703671 → 0.031772**, input-side normalized WHT plus straight-through **0.699125 → 0.032368**. This refutes inevitable immediate collapse for this surrogate alone. A routed W4 language bank still needs a randomized BF16 versus fake-W4 experiment tracking dead experts, sign flips, clipped fractions, early loss, convergence and packed latency. See [Bengio et al. on surrogate gradients](https://arxiv.org/abs/1308.3432).
- Eight bidirectionally denoised positions change the joint sampling problem. Two or three denoising sweeps read weights two or three times when cold, with possible extra cache finalization. Eight proposals give at most $8/S$ positions per weight sweep before failed or revised positions. Rebuilding the clean prefix, training on $2T$ with mixed masks, and generating consistent carries need separate accounting. A shortlist loses normalization mass unless it specifies a normalized hierarchy or exact correction. English hot-token coverage cannot certify code or other scripts.

**Verdict.** Reject the three-way stack. It would require debugging a discontinuous scheduler, two different approximate memories, numerically delicate solves, a low-bit optimizer and a new sampling objective simultaneously.
## 3. Loom | The operation

I chose option (b). A small byte classifier has fixed rows and temporary rows. The temporary rows are **functions of the past that will be applied to inputs as they arrive**. The expensive weights create the functions in one batch. A token inside an unfinished span still gets its own nonlinear evaluation and 256 logits.

In three lines, with column feature $f_t$, last release $b\le t$, release views $X_b$ and $J=2\mathbf1\mathbf1^\top/R-I$,

$$ A_b=\mathrm{SiLU}(X_bU)V,$$
$$ Z_b^0=P,\qquad Z_b^{j+1}=\tanh(A_b+J Z_b^j\,\mathrm{diag}(.75\sigma(g))),$$
$$ \ell_t=O^\top\mathrm{SiLU}\left(\begin{bmatrix}F\\Z_b^K\end{bmatrix}f_t/\sqrt D\right),\qquad p(x_{t+1}\mid x_{\le t})=\mathrm{softmax}(\ell_t).$$

This is a proposal for a specific composition. [Fast weight programming](https://arxiv.org/abs/2102.11174), [equilibrium models](https://arxiv.org/abs/1909.01377), [exact suffix prediction](https://arxiv.org/abs/2401.17377), [BLT](https://arxiv.org/abs/2412.09871) and [H-Net](https://arxiv.org/abs/2507.07955) precede it. The distinguishing choice here is to **replace** a whole group of classifier rows from independent prefix gathers at each release. There is no recurrent accumulation of old fast weights. No all-pairs attention, residual depth stack, bank, denoising or implicit inverse is needed.

### Exact input and clock contract

Use zero-based positions, a separate state per sequence, raw bytes $0,\ldots,255$, and a fixed zero embedding for $\bot$. Train $E\in\mathbb R^{256\times e}$, $F\in\mathbb R^{N\times D}$, $P\in\mathbb R^{R\times D}$, $U\in\mathbb R^{D\times H}$, $V\in\mathbb R^{H\times D}$, $g\in\mathbb R^D$, $O\in\mathbb R^{(N+R)\times256}$. $D=5e+8$. No biases. The seven tensors are the whole parameter list.

1. **Commit a byte.** Append $x_t$ to the tape. Let $q_t=x_{t-7:t}$ be eight bytes inclusive when available. Define $j(t)=\max\{s:7\le s<t,\ q_s=q_t\}$. The exact successor $c_t=x_{j(t)+1}$ on a hit, otherwise $\bot$. Since $j+1\le t$, overlap is legal, even on constant runs. The other prefix coordinate is $u_t=u_{t-1}\operatorname{xor}x_t$, $u_{-1}=0$.
2. **Form the feature.** Concatenate $E[x_t],\ldots,E[x_{t-3}],E[c_t]$ and the eight little-endian signs $2\,\mathrm{bits}(u_t)-1$. Missing byte embeddings are zero. A missing whole feature is a zero vector. The XOR is an explicit eight-bit parity prior and has no claim to general stack manipulation.
3. **Release once per frame.** Within each group $4m,\ldots,4m+3$, release on the first of HT, LF, space, comma, period or colon, falling back at offset three. No release on a still-open truncated tail. Equivalently $b_t$ is true iff no earlier delimiter in this frame and either a delimiter now or offset three. Gap 1–7, age 0–6 after startup. Exactly $T/4$ refreshes for aligned full frames. The choice of *when* is causal and content-dependent, the amount of work is fixed. This hand-set punctuation prior may fail badly on binary data or languages without spaces. There are no trainable event or routing parameters.
4. **At release $b$**, row $r$ looks back $l_r=r$ for $r<8$, then $l_r=8·2^{r-8}$, up to 1,024 for $R=16$. Set
$$X_{b,r}=f_{b-l_r}\odot(1+f_b/2)+f_b/2+P_r$$
using row orientation here. The interaction conditions a lag on the release, and $P$ labels the lag and seeds iteration. Calculate the three-line operation with $K=4$. Before the first release use zero temporary rows. No position is scored with rows from a later release. A practical first-byte convention is uniform probability and loss excluded, identical for every arm.

### Parallel train and incremental decode

**Train.** Pack the exact eight bytes into one fixed-width 64-bit word. Signed ordering is fine for equality. Stably sort each sequence by key with time as the tie-break, take the immediately preceding equal valid item, and scatter its successor back. A padded early word cannot win because its end must be at least seven. Prefix XOR is eight parallel sums modulo two. Compute each four-way release locally, pack using a prefix count, gather lag rows with left zero padding. Run both projections on $(\sum_b1)R$ rows per sequence and $K$ parallel row updates. Gather the rows of the most recent release by inclusive event count and evaluate every classifier in parallel. The reference materializes `z[t]` for clarity. A serving-oriented training kernel should group the 1–7 consumers or gather by index in the matmul. Full-frame batches can use one offset per frame and avoid `nonzero` synchronization.

With teacher forcing, minimize $-\sum_t m_t\log p(x_{t+1}\mid x_{\le t})/\sum_t m_t$ with fixed loss mask $m_t$. Backpropagate through the $K$ actual iterations. For upstream $G_{j+1}$ let $D_j=G_{j+1}\odot(1-(Z^{j+1})^2)$. Add $D_j$ to the anchor gradient, propagate $J^\top D_j\,\mathrm{diag}(.75\sigma(g))$ to $Z^j$, and reduce $(JZ^j)\odot D_j$ over rows times $.75\sigma'(g)$ for the gain. Sum contributions from all consumers and from both uses of $P$. The addresses depend on observed bytes alone.

For fixed word width a stable radix sort via prefix counts has $O(T)$ work with a digit-pass constant and $O(\log T)$ parallel depth. A comparison sort can instead cost $O(T\log T)$ work. The CPU `argsort` makes no parallel runtime promise. Dense work is $O(T[(N+R)(D+256)+RDH/4+KRD/4])$. Span across time is scans/sort plus $K$ row reductions, with no chain over frames. Naive training storage includes $O(TRD)$ repeated rows and $O(TR(H+KD)/4)$ saved intermediates. Packed documents must reset the keys, parity, frame origin, lags and current rows together.

**Decode.** After sampling or receiving $x_t$, set the previous complete key's successor to $x_t$, then look up the new key. Append, update XOR, push $f_t$ into the lag ring, check one frame flag, possibly replace $Z$, and emit. The order *write then query* handles overlapping suffixes. At $t=7$ there is a query but no previous full key. A rollback needs the previous dictionary value and control state plus any overwritten ring entries and rows, or replay. Rollback is outside the ledger.

**Equivalence.** Immediately after the write, each lookup returns the value following the largest earlier equal key, exactly the stable predecessor. Inductively XOR and the within-frame flag agree with their prefix computations. At a release all lags index committed features, so the deterministic row map agrees. Between releases the latest compiled matrix is unchanged. This proves equality over the reals and prefix independence for every length. Different GEMM reduction orders allow roundoff.

### Which invariant each part buys

| Part | Invariant and removal test |
|---|---|
| Ordered byte tape with exact keyed successor | Prefix extension is injective. Reading one indexed successor has unit gain in payload coordinates under fixed addressing. Removing the index retains the tape but loses bounded-work long-distance exact lookup. Dropping the tape leaves an overwrite cache that cannot reconstruct arbitrary history. |
| XOR coordinate | Each fixed byte permutes 256 states, giving exact parity over any gap. Removing it leaves prefixes with identical local windows, sampled lags and miss keys but different parity. It is a deliberately narrow hard prior. |
| Current feature and fixed rows $F$ | Fresh nonlinear computation and a working classifier even before the first event. Without both fresh conditioning and an alternate token path, a held vector produces identical predictions through a span. Removing only $F$ makes the zero-row startup uniform. |
| Causal frame and held rows | One fixed-budget release per frame and a route for the past to change the present decision function. Rigid timing preserves the budget. Only an ablation can justify punctuation timing. |
| Distinct lag rows and shared $U,V$ | Lag coverage and $R$ actual uses per streamed matrix element. Reducing to one row removes the spatial reuse argument. Identical rows would waste it. |
| Anchored bounded feedback | $J$ exchanges row information without changing Frobenius norm. The bounded gain makes refinement contractive. Removing the anchor from subsequent iterations drives the unforced map to zero. One pass remains a valid classifier and is the correct null for the usefulness of iteration. |

**Separation proof.** For fixed $A$, $J^\top J=I$ and elementwise tanh is 1-Lipschitz. Thus $\|\Phi_A(Z)-\Phi_A(Z')\|_F\le q\|Z-Z'\|_F$, $q=.75\|\sigma(g)\|_\infty\le.75$. There is a unique fixed point, $\lambda_{\rm depth}\le\log q<0$, and $\|Z^K-Z^*\|\le q\|Z^K-Z^{K-1}\|/(1-q)$. The anchor is injected each iteration, with total sensitivity bounded above by $1/(1-q)$ for a fixed seed. This does not guarantee large gradients through saturated tanh, bounded derivatives of $A$ with respect to inputs, or better NLL at larger $K$.

If all temporal state contracted by $q$, after $n$ identical inputs an $L$-Lipschitz readout could distinguish old states separated by $\Delta$ by at most $Lq^n\Delta$. A fixed positive retrieval margin would eventually be impossible. Here the payload inclusion $v\mapsto(v,x)$ has $I^\top I=I$ on old coordinates. XOR is an involution for a fixed input. The **joint** process cannot have a strictly negative maximum exponent on every direction. A fixed-key gather has a one-hot derivative with respect to continuous payloads, while a byte edit can also change the discrete address. Multiple reads can amplify the aggregate gradient. These distinctions matter.

**Why the loop may deserve deletion.** The reflection is cheap because it only uses a mean. It never mixes feature columns. In the unsaturated linear region its fixed point for column $a$ with gain $v$ reduces to $(I+vJ)a/(1-v^2)$ since $J^2=I$. In saturation, extra iterations may also do little. The single-pass control is essential. Likewise, the four-byte and eight-byte constants, XOR coordinate, geometric lags and punctuation rule are test choices. They do not follow from a uniqueness theorem. In the 256-position screen the longest three lags (256, 512, 1,024) always see zero past features and still consume row work. At 1,024 the last is still unused. Extrapolation tests whether previously unseen nonzero lag inputs help or hurt. Contraction in depth supplies no temporal generalization guarantee.

**Explicit counterexample.** After `abcdefghXabcdefghYabcdefgh` the latest answer is Y. A request for the first answer X fails. The tape preserves X but this read port cannot express that query. For an even stronger failure, place two equal-length prefixes with different old unqueried bytes of the same XOR before a common run of more than 1,040 identical bytes. The lag ring, XOR, current successor and classifier can agree exactly. Asking for the differing old byte without an identifying address is impossible for this readout. Long repeated indentation and duplicated keys belong in the kill suite. No general reversible stack, fuzzy search or unlimited copy theorem is claimed.
## 4. Batch-one ledger

**Units.** A multiply-add counts two useful FLOPs. Report dense matrix products and attention contractions. Elementwise functions, normalization, integer work, sorting, softmax, synchronization and launch latency are excluded from this arithmetic numerator. All numbers below are exact within a specified traffic model, with the imported Qwen figures rounded. Actual external DRAM transactions require counters. The RTX 3080 uses GDDR6X, so “HBM bytes” here means off-chip traffic on either device.

### Loom

Set $W=ND+256(N+R)$ and $a(x)=32\lceil x/32\rceil$. Unique parameters and mean work per emitted byte over complete frames are

$$P_{\rm total}=256e+RD+D+2DH+W,\quad
\mathcal F_{\rm fast}=2(W+RD),\quad
\mathcal F_{\rm event}=4RDH,\quad
\bar{\mathcal F}=2(W+RD)+RDH.$$

All parameters except the selected embedding rows are used on events. Only fixed classifier weights, embedding rows and the cached temporary matrix are needed on ordinary steps. The $K$ loop has no dense projection. For example each extra iteration can be implemented with $(R-1)D$ adds, $D$ scales, $RD$ subtractions, $RD$ multiply-adds and $RD$ tanhs when the gain is prepared. No AI credit for extra iterations.

**Index contract.** In the reference the streaming oracle uses a tuple dictionary. `PrefixIndex` independently implements a compressed binary radix trie on full 64-bit keys. Allocate one 32-byte record per leaf or internal node with exact keys at leaves, full successor byte plus validity, and 32-bit indices. Rewrite the last leaf on arrival, traverse the current key from root, remember the path, and on a miss splice a leaf and a branching node at the first differing bit. Paths strictly increase bit index. This gives at most 64 branches and a leaf, plus one old-leaf store and up to three splice stores. Reserve **69 sectors** per byte, even on hits. This is a conservative fixed charge, assuming the path and retained leaf update fit on chip and no extra read-for-ownership. The trie test reaches 64 decisions. One query per byte may be latency-bound even when traffic is small.

**Staged BF16 schedule.** Cold reads once per listed operand, packed matrices, aligned embedding rows, BF16 writes, FP32 accumulation, and row iteration resident by feature column. Reserve one sector for the byte append and two for control load/store. Read five embedding rows even for missing entries. Write and read the new feature, read temporary rows, stage the hidden vector and write 256 logits. On an event fetch the lag block, separately broadcast the current feature, read $P$ twice and $g$ once, stage $X$, activated hidden and $A$, and store new $Z$. For the listed shapes the large buffers are sector multiples. Charge each selected E row as if individually aligned. Storage for row padding, if used, is outside the parameter count.

$$B_f=2W+5a(2e)+32(69+3)+4D+512+2RD+4(N+R),$$
$$B_e=4DH+16RD+4D+4RH,\qquad \bar B=B_f+B_e/4,\qquad \mathrm{AI}=\bar{\mathcal F}/\bar B.$$

The $16RD$ consists of lag read 2, $P$ reads 4, $X$ round trip 4, $A$ round trip 4 and $Z$ write 2, in bytes per element. A ring of 1,025 features suffices. A 32-byte control block can hold the latest key, XOR, phase, previous leaf handle, root and allocation and ring cursors. The temporary path needs up to 64 records of a node handle and branch choice. Spill traffic would exceed the index charge. For $R=16$ the reserved persistent state excluding parameters is $32(2T-1)+T+2D(1025+R)+32$ B, including the raw tape. Temporary buffers, allocator fragmentation, optimizer and runtime are separate. The eager verifier stores the full feature list for independent checking. The ledger models the bounded ring, packed trie and a tiled implementation.

| $(D,N,R,H)$ | Unique params | $B_f$ | Extra $B_e$ | State B at 4,096 bytes | State B at 1,048,576 bytes |
|---|---:|---:|---:|---:|---:|
| (128,128,16,3521) | 962,944 | 114,816 | 2,061,376 | 532,736 | 68,423,936 |
| (2048,2048,16,49152) | 206,188,544 | 9,534,336 | 406,331,392 | 4,530,176 | 72,421,376 |

**Where it can fail.** Processing 16 distinct views per projection gives 16 useful multiply-adds per element read from $U,V$. This is spatial reuse at one event. Holding the classifier across predictions amortizes work and traffic together. If the 16 rows instead stream both matrices separately, add $15DH$ B per emission to the model. AI collapses to **0.990680 / 0.999418** for the two sizes. The event byte bill is 3.45× / 3.74× the mean. At $R=16$ the down-projection may have too few output tiles to occupy the device. Split-K can cost partial-result writes. $H=3521$ also requires ragged or padded tiles. Loop fusion, row diversity and useful quality per training FLOP must be measured.

### Comparators

For an untied dense Llama-style MHA model with $L$ layers, width $d$, SwiGLU width $h$, vocabulary $v$, two scaled RMS norms per layer and a final norm, define $w=L(4d^2+3dh)+dv$, $p=w+dv+(2L+1)d$. At $T$ attended positions the cache occupies $4LdT$ B. Charge $\mathcal F=2w+4LdT$ and $B=2(p-dv)+2d+2v+4LdT+4Ld$ for weights, one embedding, logits, KV reads and append. This favors the baseline with fused intermediate storage. GQA would reduce the KV denominator and change AI. The small model has 962,944 parameters, the large one 3,819,046,912 including both vocabulary matrices.

| B=1 model | Context in native steps | Useful F/step | DRAM B/step | F/B |
|---|---:|---:|---:|---:|
| Loom small | 4,096 and 1,048,576 | 7,321,600 | 630,160 | 11.618636537 |
| Loom large | 4,096 and 1,048,576 | 1,620,123,648 | 111,117,184 | 14.580315930 |
| Llama (128,5,296,256) | 4,096 | 12,343,296 | 12,349,440 | 0.999502488 |
| same | 1,048,576 | 2,686,212,096 | 2,686,218,240 | 0.999997713 |
| Llama (2048,32,11520,248320) | 4,096 | 7,694,450,688 | 7,695,479,808 | 0.999866270 |
| same | 1,048,576 | 281,498,615,808 | 281,499,644,928 | 0.999996344 |
| Qwen4 MoE, source `2.3 | 4,096 | ≈7,056,000,000 | ≈6,817,000,000 | ≈1.04 |
| same | 1,048,576 | ≈9,730,000,000 | ≈7,486,000,000 | ≈1.30 |

The small models share byte units. The large dense row and Qwen use subwords. For an observed $s$ bytes per subword, compare $s\bar B,s\bar{\mathcal F}$ for Loom at $sT$ bytes to the subword rows at $T$. At illustrative $s=4$ the large Loom costs 444,468,736 B and 6,480,494,592 F per subword-equivalent, with four serial emissions. The 206M-weight model may have much less knowledge capacity. The million-position dense row is hypothetical and exceeds the target device's memory. Neither high AI nor fewer parameters proves higher throughput at equal quality.

## 5. Independent CPU results

Run from this directory with Python 3.12.16 and PyTorch 2.15.0+cu132 on CPU. Each command runs the entire suite. No network, datasets, GPU probes, external imports beyond PyTorch or bare Python assertions. Model tensors default to CPU and one thread. All three stdout files had SHA-256 `4eecdca8563d93522df93a9c5ab4ca426d72f8bc0cf226d241c0bb12e1ce9a6a`.

```bash
export CUDA_VISIBLE_DEVICES=""
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B verify_genesis_round1.py
"$py" -I -O -B verify_genesis_round1.py
"$py" -I -B -W error verify_genesis_round1.py
```

| dtype | Suffix leak | Max step or truncated-prefix difference | Min–max tensor gradient RMS across three seeds | First-batch zero coordinates / persistent zeros |
|---|---:|---:|---:|---:|
| FP64 | 0.0 | 1.11022302e-15 | 3.83475921e-05 – 0.00108790439 | 0 / 0 |
| FP32 | 0.0 | 1.1920929e-06 | 3.83475905e-05 – 0.00108790437 | 0 / 0 |
| BF16 | 0.0 | 0.0009765625 | 3.83443678e-05 – 0.00108775994 | 5 / 0 |

- Every suffix cut in a three-by-39 fixture changed at least one future release, 38/38. Compare earlier logits, byte addresses, XOR bits, event decisions and held rows. Also run every truncated prefix and independent streaming steps at all 117 positions. Discrete differences must be exactly zero. The test does not claim exhaustive enumeration of byte strings.
- Seeds 370–372, $e=16,N=96,R=8,H=128$. Cover every byte via permutations with repeated suffixes. Cross-entropy alone reaches all seven tensors including $g$. Require finite RMS in $(10^{-8},0.1)$ and max absolute coordinate below one. No coordinate stays zero across two batches. FP64 all-parameter gradient difference against streamed autograd on a random linear logit functional is **1.77635684e-14**. This is an initialization screen.
- For $D=28,R=4$ the full 112-square Jacobian at iteration 24 has norm **0.398898022**, radius **0.396790526**, global bound **0.425740855**, max adjacent update ratio **0.395152516**, final delta **5.52e-10**. Old-coordinate inclusion and a representative XOR permutation have max singular-value error **0.0**. All 256 XOR permutations invert exactly. In the parallel and streaming memory paths a 1,048,576-zero gap preserved payload **234** and XOR **234**. This last check bypasses neural emission. The independent radix index agrees on 8,729 positions, reaches depth 15 on that input and 64 under adversarial insertion.

**Learned tests.** Separate FP32 models from seed 370, $e=24,N=128,R=4,H=32,K=4$, AdamW LR .027, weight decay .01. Each task has its own weights except recall, which uses the copy checkpoint. All predictions come from 256-way argmax. No output override. Step counts are fixed. All three processes replay the same experiments.

| Test | Training → test | Result and limitation |
|---|---|---|
| Held rows essential | 80 updates on paired 11-byte sequences. Hidden positions 1–2 both equal the target bit, canceling in XOR. A release at position 7 sees the pair via lagged features. Positions 7–10 share the rows. | **1,024/1,024** held-out bit classifications. Zeroing the compiled rows makes paired logits identical, ceiling 50%. This is a classification probe at four ages. |
| Free-running copy | 180 updates on repeated random 24-byte strings separated by four noise bytes. Test on 534 bytes including NUL, high bytes, newline, three spaces and CRLF, followed by 63 fillers and just the initial eight-byte cue. | **526/526** generated continuation bytes. The discarded three-byte version failed after 105 correct predictions because offsets 105 and 489 had successors 1 and 5. The new test retains that conflict. Eight-byte conflicts still fail first-write semantics. |
| Associative recall | Same copy model, 256 distinct eight-byte keys with only one varying byte, random permutation of all 256 values, 4,096 fillers and shuffled queries. | **256/256** value logits and exact addresses. Each key queried once. Repeating a query can overwrite the previous association with the observed continuation. |
| Addition | 150 updates on 10-bit little-endian streams. At column $i$, supply $2a_i+b_i$, predict $4+s_i$ and feed the predicted byte back. Test 12 pairs, including all ones plus one, and a final zero-input column. | **1,548/1,548** predictions at 128 bits plus overflow. The preceding pair and output suffice to reconstruct carry. This is online addition with feedback, a weaker problem than arbitrary printed arithmetic. |
| Prefix parity | 70 updates, length 32, then one independent length-4,096 binary stream. | **4,096/4,096** prefix logits. The classifier learns to decode a built-in parity coordinate. General state tracking needs a separate test. |
## 6. Preregistered Stage 1 · one local RTX 3080, $0 external spend

**Protocol only.** No kernels or GPU training were run in this round. Use the existing 10 GB card after it becomes available. Hard stop at **2,580 seconds (43 min)** including setup, warmup, evaluation and reporting. A run that misses a required checkpoint is inconclusive for quality and fails the engineering gate. No extrapolating missing tokens, buying compute or extending the timer. This is a rejection screen, too small to establish scaling.

### Six arms, two seeds, exactly 962,944 trainable scalars each

Use byte vocabulary 256, no trainable padding or dummy parameters. Count all expert weights, separately log routed active elements, and refuse any count mismatch before launch. Use separate embedding and output matrices for both baselines. Explicit shapes remove the ambiguity in “60M active / 120M total.”

| Arm | Specification |
|---|---|
| L | Llama-style, 5 pre-RMS blocks, $d=128$, four 32-wide MHA heads, full RoPE base 10,000, bias-free SwiGLU width 296, final RMS. $65536+128+5(4·128^2+3·128·296+256)$. |
| Q | Qwen4-Mini, $d=128$, three GDN followed by one QSA. Every block has two 4-stream HC mixers, low rank 16, a shared gated expert and eight routed SwiGLU experts of width 32, top two renormalized. Final HC mixer and one 128-scale final RMS. Details below. |
| A | Loom $(e,D,N,R,H,K)=(24,128,128,16,3521,4)$ with the exact clock above. |
| B | Rigid stride four, release only at offset three. Same initialization, lag set, state and iteration. This removes all content dependence of timing. |
| C | Single pass $K=1$ with $Z^0=P$. All parameters still participate including $g$. Same anchor and GEMMs. |
| D | Independent phase control. For each frame draw an offset uniformly in 0–3 from a seeded stream independent of the bytes. Freeze this choice for the paired train and decode example. Same release count and irregular gaps, no delimiter information. |

Q uses four 16-wide key heads and eight 16-wide value heads, causal depthwise kernel 4, normalized Q/K, learned decay and sigmoid gates, FP32 recurrent state, source GDN update. QSA has four 32-wide queries, one KV head, output gate, Q/K RMS, eight rotary coordinates, two 48-wide index queries and one index key, first eight coordinates rotary, group four, 64-token budget plus incomplete tail. Use base 10,000. Include the source router balance loss at .001. The hard index has no gradient from membership. Give its scores an explicit .01 auxiliary cross-entropy over complete groups with uniform target on groups containing the next byte, skipping queries with none. This target is training-only, forbidden in forward selection. This is a disclosed Mini training choice. Omit PLE, MTP and vision. The final RMS is a scaling choice. These choices define a controlled scaled hybrid for this experiment.

$$P_Q=65536+128+3(128·528+1024+32)+128·592+160+9(1024·16+512)+8·512·4+4·128(9+27·32).$$

The terms are vocabulary, final norm, GDN, QSA projections and norms, HC mixers, HC injections and MoE. Per token $4·3·128·6·32=294,912$ specialist weights are inactive, apart from aggregate batch reuse. The index scores use a dense rectangular implementation if needed, with incomplete and future groups excluded from the useful count. Keep every expert eligible with grouped dispatch and no token dropping. Do not compare a Python expert loop with a fused challenger.

### Exact accounting and matched snapshots

Use the same useful **training matrix-work convention** for all arms, six FLOPs per mathematical forward MAC for forward and two reverse products. Count causal nonmasked pairs, actual routed experts, depthwise products, GDN prediction, correction and read, all eligible index scores, and every next-byte head. Evaluate all head positions even where the loss is masked. Exclude scalar activations, decay, loss, norm, the reflection, optimizer, padding work and execution-specific recomputation. This yields exact equality of the stated algorithmic charge. Executed GPU instruction counts can still differ. Record padded work and wall time separately, especially for C.

For a sequence of $t$ input positions, each predicting the following byte, the charged MACs are

$$
\begin{aligned}
M_A(t)&=M_B(t)=M_C(t)=M_D(t)=3,660,800t\quad(4\mid t),\\
M_L(t)&=t[5(4·128^2+3·128·296)+128·256]+640t(t+1),\\
M_Q(t)&=667136t+96\sum_{i=1}^t\lfloor i/4\rfloor+
256\sum_{i=1}^t[\min(64,4\lfloor i/4\rfloor)+(i\bmod 4)].
\end{aligned}
$$

At 256 the values are 937,164,800, 279,871,488 and 175,319,040 respectively. The verifier checks the following exact integer schedule. Each arm's fixed-work snapshot costs **11,515,881,062,400 FLOPs**.

| Arms | Full 256-position examples | Additional real LM lengths | Total input bytes |
|---|---:|---|---:|
| A/B/C/D | 2,048 | none | 524,288 |
| L | 6,854 | 160, 169, 204, 224, 254 | 1,755,635 |
| Q | 10,944 | 64, 133, 210, 248, 255 | 2,802,574 |

Use identical full-example order for each seed. If a count ends inside a batch, take its leading examples and start the next batch at the following example. Keep the same training RNG stream for additional full examples and a separate one for the five LM tails. Save a **same-data** checkpoint after the first 2,048 examples. The five short examples for each baseline are fresh windows in a final masked batch. If using padding, bill only valid positions and log the overhead. Take the **equal-work** checkpoint at the table endpoint and continue full batches to the **equal-time** checkpoint. Compare the equal-work models at a common 140-second deadline and separately the last complete models that used the full time opportunity. The former allows unused slack. The latter never idles to manufacture parity. The same wall-clock ceiling applies to both. Identical realized compute, data and busy time cannot generally be imposed simultaneously on different kernels.

### Data, training and scoring

- Use the verified local path `~/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/`. SHA-256 for `train-00000-of-00001.parquet` is `e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7`, validation `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c`. Join rows of `text` with LF, raw UTF-8, no lowercasing. Sample 257-byte train windows by seeded permutation of nonoverlapping starts, reshuffle on exhaustion. Use validation in order, first 128 disjoint windows of 257 and separately first 32 of 1,025. Never tune on test. Score mean nats/byte, also divide by $\ln 2$ for bits/byte. A window reset is a sequence boundary.
- Each 16-example full training batch has eight LM and two each of the four tasks below, shuffled. Draw independent train and evaluation streams with Python `random.Random` seeds $s$ and $10000+s$. Use $s=370,371$. Fix and hash generated manifests before launching, reuse across arms. For synthetic examples use one ID byte $240+2i+j$ for zero-based task $i$ and stratum $j$, then the specified format, right-fill unused positions with byte 255 after the answers, and mask everything except answer positions. Generate exactly $t+1$ bytes per window, reserving space for all labels. Equal weight per example after averaging active positions. Evaluate 128 held-out examples per task at $t=256,1024$. Report query accuracy and entire-answer exact match, plus a fixed 16-example free-running subset per task and length, batched across examples. Feed each generated answer back, supply only specified prompts and later exogenous inputs. Stop an exact-match trial at first error. Full-answer exact match under teacher-forced argmax is equivalent for deterministic greedy decoding up to the first error.
- Use AdamW $(.9,.95)$, $\epsilon=10^{-8}$, decay .1 on matrices only, global clip 1, linear warm-up over 16 updates to .001 then constant. FP32 masters, optimizer, reductions and GDN state, BF16 products and storage, dropout zero. Initialize Loom as in the reference. Baseline embeddings normal SD .02, projections fan-in normal, norm gains one, GDN $A_{\log}=0$, time bias $-3$, residual outputs scaled by $1/\sqrt{2L}$. All variants A–D clone the same tensors. No tuning, QAT, distillation or auxiliary algorithm labels beyond the stated objectives. Use fused causal SDPA, available fused GDN, grouped MoE and a vectorized address operator. All routes must match reference outputs before timing.
- Rank the four task families equally. Define macro accuracy as the unweighted mean of the eight strata's fractions of correctly predicted answer bytes under teacher forcing. Track whole-answer exact match separately. Report individual strata, clustered paired 95% bootstrap intervals (10,000 resamples of shared evaluation windows or examples within each seed) and both seed results. Two seeds cannot identify a population-level scaling effect.

| Task | Fixed generator and traps |
|---|---|
| State | Alternate prefix parity and a noncommuting four-state machine. Start at 0. For a fair bit use XOR in parity, or apply cycle $(0123)$ for 0 and swap $(01)$ for 1. Emit state as byte $16+s$ after each 16 input bits. Use $\lfloor(t-1)/17\rfloor$ groups. The second stratum breaks the XOR shortcut. |
| Recall | Write $n=\lfloor t/32\rfloor$ records of eight key bytes and a uniform value. Use unique random keys in half, seven shared bytes plus unique final byte in half. Shuffle keys and ask once per key in the final $9n$ bytes, with random filler between records and queries. Use record and query order independent of value. Separately report repeated-key latest-write and first-write conflicts as negative controls. |
| Copy | Source length $m=\lfloor t/3\rfloor$, gap of $t-2m$ noise bytes, first eight source bytes as cue, then generate $m-8$ remaining bytes. Half uniform bytes, half repeated lines built from LF, 0–16 spaces, tab or colon and random identifier bytes. Include long same-key conflicts, never reject ambiguous samples. |
| Arithmetic | Half interleaved binary as in the proof, $\lfloor t/2\rfloor-1$ operand columns and one final zero column, including all-ones-plus-one every eighth example. Half conventional ASCII `a+b=` with two fixed-width $w=\lfloor(t-3)/3\rfloor$ decimal operands, full $w+1$ digit zero-padded answer. This tests carry and retrieval without the online shortcut. |

### Clock and kill rules

1. **150 s** for cache checks, data, compile and warm-up. Reset parameters, RNG and all state afterward. Then 12 slots of **140 s train + 55 s evaluation and timing** in order L,Q,A,B,C,D for 370 and reverse for 371. Reserve **90 s** for final aggregation. $150+12·195+90=2580$ s. Include input transfer, sorting, optimization, dispatch and checkpoint copies. Synchronize each update for the deadline using monotonic time. Keep the last update finished by the deadline. Count overruns against the slot. A missing comparable kernel or any required measurement is a failed readiness gate. No CPU results are substitutes.
2. At matched work and again at matched time, require A against **each** of L and Q in **both seeds** to improve 256-byte LM by at least **0.08 nat/byte** or 1,024-byte macro answer accuracy by **15 pp**, using the same winning metric across arms. Require the paired interval to exclude zero, LM regression at most **0.02** and macro regression at most **2 pp** in either case. Also report the same-data result. Failure kills promotion.
3. To retain the clock, beat **both B and D** by **0.03 nat/byte** at fixed work in both seeds. To retain iteration, beat C by **0.01 nat/byte or 3 pp** on 4× macro accuracy with no LM regression above **0.01**. At $K=8$ require no nonfinite values, no rise over **0.01** nat/byte and no loss over **2 pp** versus $K=4$. Stable iteration alone gives no reason to spend more loops. Drop any component failing its test.
4. At 4× require at least **95% per-query recall**, **95% random-copy byte accuracy**, **90% online sum-bit accuracy** and **90% parity query accuracy**, with each dropping at most **5 pp** from 1×. Require the noncommuting, formatted copy and printed decimal strata each within **5 pp** of the better baseline. Publish absolute levels and exact-match floors even on ties near zero. Kill for a single future leak, crossed document, wrong address, NaN, persistent dead tensor across ten updates, or FP64 step error $\ge10^{-11}$. Re-evaluate sampled anchors in FP32, enforcing $\|\Phi(Z)-\Phi(Z')\|_F\le.75\|Z-Z'\|_F+10^{-5}\max(1,\|Z\|_F,\|Z'\|_F)$ for every batch.
5. Use batch-one caches of the trained equal-work model prefilled with the same 4,096-byte validation prefix, then 32 warm-up steps and five timed 128-step replays from identical restored states with fixed continuation bytes, next-logit argmax included. Time synchronized end-to-end blocks and record per-step GPU events for median and p99 split by release. Separately time prefill, record peak allocated and reserved VRAM including model and cache, and sample read/write DRAM counters outside timed runs when available. Include the live index and cache writes, forbid precomputed future addresses. Replay 128 greedy generated steps as a cross-check. Require **≥1.8×** median replay bytes/s versus the faster baseline at no greater allocated peak than either baseline and p99 ≤**2×** the faster baseline's p99. Missing counters leave the AI hypothesis unmeasured. Failure of speed or memory kills the systems claim.

**Round-two decision.** Advance only if every required gate passes. In particular, a copy win caused by giving the model an exact suffix lookup cannot rescue a loss on language, timing controls or unfamiliar state transitions. The critical observation to seek is whether a cached classifier built from several independent views learns a useful function of the next few unknown bytes.
