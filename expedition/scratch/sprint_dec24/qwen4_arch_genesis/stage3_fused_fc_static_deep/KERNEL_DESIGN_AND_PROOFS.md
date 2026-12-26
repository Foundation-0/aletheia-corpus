# Fused fc_static_deep kernels | CPU preflight

**Scope.** This package targets the four `HouseholderDeltaLayer` blocks and one global NoPE attention layer in [Stage-2](../stage2_fcnet_v2/architecture_v2.py). The [verdict](../stage2_fcnet_v2/STAGE2_GPU_VERDICT.md) records 1,195.2 B/s for graph decode at 4K. Its overall scientific verdict was FAIL. The sparse pruning measurements came from a different arm. [SOP27](../../SOP27_WHY_PEEL_DELTA35_STATIC_DISPATCH.md) motivates a fixed chunk schedule and a context-dependent sparse crossover. No Stage-3 GPU timings were collected.

## Householder-Delta contract

Import `fused_householder_delta` as `chunk_gated_delta_rule` in the consuming model. Call it on **raw** projections, after computing `g = -exp(A_log) * softplus(a_raw + dt_bias)` and `beta = 2 * sigmoid(b_raw)`. The layout is `q,k [B,T,Hk,D]`, `v [B,T,Hv,E]`, `g,beta [B,T,Hv]`, `initial_state [B,Hv,D,E]`. Return `(y, final_state)` with `y [B,T,Hv,E]` in query dtype and the state omitted by default. For `T=0` the optional final state is the original input state. As in Stage-2, grouped queries and keys repeat onto an integer multiple of heads. The caller supplies finite, normally scaled activations, nonpositive log retention and β in (0,2). Floating-point sigmoid can round to an endpoint, so the equations never divide by β or by retention.

`fused_householder_delta` uses one forward launch and one first-order backward launch at `C=32, D=E=16` on CUDA with BF16, FP16 or FP32 inputs. It dispatches to the differentiable `householder_delta_chunk_vectorized` for CPU, FP64 and other widths. The tensor implementation supports C=32 or 64. `compiled_householder_delta` is its lazy full-graph Inductor entry point. Use the explicit compiled entry point to amortize compilation across repeated shapes. Set `FLA_TILELANG=0` before loading any third-party FLA code. The module pins this on import, checks it at each fused launch on sm_90+ and rejects Triton older than 3.7.1, including prereleases of that threshold. There is no FLA dependency. The local environment has Triton 3.9.0.

## Forward equivalence

Suppress batch and head indices. Treat per-token vectors as columns and stack their transposes into matrices. For raw \(x_i,z_i\), let \(n(x)=x/\sqrt{x^\top x+10^{-6}}\), \(q_i=n(x_i)/\sqrt D,\ k_i=n(z_i)\). With \(a_i=e^{g_i}\),

\[
 M_i=a_i S_{i-1},\qquad r_i=v_i-M_i^\top k_i,\qquad u_i=\beta_i r_i,
 \qquad S_i=M_i+k_i u_i^\top,\qquad y_i=S_i^\top q_i .
\]

Thus \(S_i=a_i(I-\beta_i k_i k_i^\top)S_{i-1}+\beta_i k_i v_i^\top\). The distinguished eigenvalue of the bracket is \(1-\beta_i\|k_i\|^2\), in \([-1,1]\). The others are one. A transition can be singular. The backward never attempts to undo it.

In a chunk of C rows, let S be the incoming state, \(p_i=\prod_{t=1}^i a_t,\ \lambda=p_C\), \(E_{ij}=\mathbf1_{j\le i}\prod_{t=j+1}^i a_t\), \(f_i=E_{Ci}\), and \(E_-\) its strictly lower part. Use diagonal matrices \(P=\mathrm{diag}(p),\ F=\mathrm{diag}(f),\ B=\mathrm{diag}(\beta)\). Compute the products by exponentiating interval sums, avoiding both division by an underflowed prefix and subtraction of two large nearly equal sums after resets. Then

\[
 R=E_-\odot KK^\top,\quad A=E\odot QK^\top,\quad W=(I+BR)^{-1},
 \quad U=WB(V-PKS),\quad Y=PQS+AU,\quad S'=\lambda S+(FK)^\top U .
\]

Indeed \(M_i=p_i S+\sum_{j<i}E_{ij} k_j u_j^\top\). Substitution in the token residual gives the **unit lower triangular** system \((I+BR)U=B(V-PKS)\). Including the diagonal in A reads the state after the update. Padded rows have zero q, k, v, g and β, giving identity state transitions and zero output. Loads and stores are masked.

The inverse exists uniquely since \((BR)^C=0\). To avoid cancellation from explicitly adding high Neumann powers, start with the 2×2 diagonal-block inverses and double block size four times in `tl.static_range`. If the current two inverses are \(X,Y\) and the connecting lower block is L, the inverse of the joined block has diagonal \(X,Y\) and lower block \(-YLX\), by direct multiplication. This is `inv -= inv @ cross @ inv` applied to disjoint pairs. The fallback computes the same blocks by levels, then composes affine chunk maps
\[
 S\mapsto (\lambda I-(FK)^\top WBPK) S+(FK)^\top WBV .
\]
Composition \((A_2,b_2)\circ(A_1,b_1)=(A_2A_1,A_2 b_1+b_2)\) is associative. Doubling the prefix span takes \(\lceil\log_2 n_c\rceil\) tensor rounds. Only the independent token oracles traverse time in Python.

## Exact reverse mode

Write a bar for a loss cotangent. In the token oracle first set \(H=\bar S_i+q_i\bar y_i^\top\), where \(\bar S_i\) arrives from later tokens or the terminal loss. The product rule gives

\[
 \bar q_i=S_i\bar y_i,\qquad \bar u_i=H^\top k_i,\qquad
 \bar\beta_i=\bar u_i^\top r_i,\qquad \bar v_i=\beta_i\bar u_i,\qquad
 \bar k_i=H u_i-M_i\bar v_i ,
\]
\[
 \bar M_i=H-k_i\bar v_i^\top,\qquad
 \bar g_i=\langle M_i,\bar M_i\rangle_F,\qquad
 \bar S_{i-1}=a_i\bar M_i .
\]

For the fused reverse pass let \(G=\bar S'\), \(J=\bar Y\), and \(Z=W^\top(A^\top J+FKG)\). Differentiate the triangular system implicitly and contract with Z. Differentiating B contributes the residual including earlier rows, and differentiating R contributes \(-BZU^\top\). With \(\mathrm{rowsum}\) summing value coordinates, this gives

\[
 \bar V=BZ,\quad \bar\beta=\mathrm{rowsum}\,[Z\odot(V-PKS-RU)],\quad
 L_A=E\odot(JU^\top),\quad L_R=-E_-\odot(\bar V U^\top),
\]
\[
 \bar Q=PJS^\top+L_AK,\quad
 \bar K=FUG^\top-P\bar V S^\top+L_A^\top Q+(L_R+L_R^\top)K,\quad
 \bar S=\lambda G+(PQ)^\top J-(PK)^\top\bar V .
\]

For log retention, holding \(k_i,\beta_i\) fixed makes \(S_i\) jointly linear in \(M_i,v_i\). Consequently
\(\langle M_i,\bar M_i\rangle=\langle S_i,\bar S_i\rangle+y_i^\top\bar y_i-v_i^\top\bar v_i\).
The next token's \(\bar g_{i+1}=\langle S_i,\bar S_i\rangle\). Telescoping gives the suffix scan
\[
 \bar g_i=\lambda\langle S,G\rangle_F+\langle U,FKG\rangle_F+
 \sum_{j=i}^C (y_j^\top J_j-v_j^\top\bar v_j).
\]
The first two terms equal \(\langle S',G\rangle_F\). The implementation recomputes Y in FP32 before rounding to the output dtype. A prefix-only loss has exactly zero terms in the unused suffix. For either normalized input \(w=\alpha n(x)\), propagate
\(\bar x=\alpha(\bar w-n(x)(n(x)^\top\bar w))/\sqrt{x^\top x+10^{-6}}\).
Use \(\alpha=1/\sqrt D\) for Q and 1 for K. PyTorch handles the external gate functions, head replication and initial-state cast.

## sm_86 execution and resource limits

Each program owns a batch/head pair. It traverses chunks in `tl.range`, saves only incoming FP32 states when training and recomputes WY data in reverse. There are no atomics, per-chunk host launches or global triangular intermediates. The feature axis is contiguous, including the three strided views from `linear(...).chunk(3)`. The kernel uses IEEE FP32 dot inputs and FP32 accumulators. Triton controls register layouts and shared-memory exchanges. There is no hand-indexed shared array to pad or variable `cp.async.wait_group` schedule. The HD loop has one pipeline stage. A zero bank-conflict claim would need hardware counters.

Offline Triton and `ptxas` checks for aligned BF16 views at H=4, row pitch 192, FP32 gates and optional FP32 states gave the following resources. Eight warps avoided spills of the suffix-gradient version that occurred with four. The backward uses 65,280 registers per block before allocation rounding, so occupancy and the bandwidth model need measurement.

| Direction | Warps | Registers/thread | Shared bytes/CTA | Spill loads/stores |
|---|---:|---:|---:|---:|
| Forward | 4 | 168 | 10,240 | 0 / 0 |
| Backward | 8 | 255 | 23,552 | 0 / 0 |

## Certified sparse NoPE decode

Use `build_sparse_archive(k,v,null_k,null_v,n_clusters=128,n_iters=6,tail_capacity=...)` on BF16 `[H,T,D]` K/V and `[H,D]` null rows. Use `archive.append(key,value)` for each new causal pair, then `out,keep = fused_sparse_gather_attn(q_scaled,archive,delta=1e-4,splits=32)`. Q is BF16 `[H,D]`, already scaled by the Stage-2 learned temperature divided by √D. D is 16, 32, 64 or 128. Use finite inputs of magnitude ≤ 2²⁰. Keep the owned archive buffers private. Rebuild before exceeding reserved capacity. Bad query magnitudes, malformed offsets or live overflow poison the output. Prebuild and warm up outside graph capture.

Spherical K-means estimates *membership* only. Stable sort packs actual BF16 K/V together into variable-length contiguous runs. The null and live prefix follow at offset T and are always retained. The selector reads only the null and O(CD) summaries, including one copied representative per cluster. It writes an exclusive prefix of retained lengths followed by the total including null and live rows. Each split intersects its disjoint interval in that logical stream with packed runs. Dropped runs have zero length and issue no K/V loads. With S splits per head the metadata scan costs O(SC). For each surviving tile, update maximum m, denominator z and numerator y by rescaling both old sums by exp(m_old − m_new), then adding weights exp(score − m_new) and weighted values. Merge the S FP32 triples by the same identity. Empty splits contribute zero. No per-token mask, dynamic host dispatch or FP64 decode arithmetic occurs.

For every nonempty cluster c, bound each logit by

    U_c = min(q · corner_c(q), q · μ_c + ‖q‖₂ ρ_c).

The sign-selected coordinate extrema and Cauchy–Schwarz give the two enclosures. Recompute ρ against the stored BF16 center in FP64, inflate by 10⁻⁶(1+ρ) before FP32 storage. Use a lower bound A on the largest logit among the null and copied representatives. In FP32 the code expands dot bounds by 16D·2⁻²³ times (1 + sum of absolute products + applicable radial term) and protects the gap comparison similarly. This dominates γ_(2D+8) for D ≤ 128 under ordinary FP32 rounding and square-root accuracy within two ulps. The magnitude cap prevents overflow. The additive pad also covers flushed tiny squares (lost norm ≤ √(D·2⁻¹²⁶), multiplied by a radius < 2²⁵). GPU arithmetic still needs auditing.

For δ>0 and T>0 compute n=⌈log₂(T/δ)⌉ with exact integers on the binary budget, G=⌈7n/10⌉. Since 1 + 0.7 + 0.7²/2 + 0.7³/6 > 2, exp(0.7)>2. Drop only runs with U_c < A − G. The maximizing witness must survive. Omitted probability p ≤ T exp(−G) ≤ δ. δ=0 keeps everything. This replaces Stage-2 sorted suffix selection with a conservative sufficient test. Pruning rates need remeasurement. If M=max|V_ij| includes null and live rows, dense=(1−p)sparse + p·omitted_mean implies infinity error ≤2Mδ.

`verify_sparse_gather_cert_fp64(q_scaled,archive,keep,delta)` independently rebuilds retained rows, checks log(drop_count)+max_dropped−max_retained ≤ log δ with FP64 padding, and compares both softmaxes. It adds an FP64 rounding allowance to the pruning bound. With optional observed output it verifies a separately supplied numerical budget against FP64 sparse and then adds it. The interpreter checks 0.008·max(1,M) per fixture. Hardware error remains unmeasured. A top-two gap strictly above twice the full error bound certifies the per-head coordinate argmax. A downstream linear readout needs its own induced infinity norm and margin. No unconditional vocabulary argmax claim follows.

CPU interpreter coverage included 100 seeds, temperature multipliers 10⁻⁶ through 10⁴, null-only, zero/one/all surviving runs, live tails, poisoned dropped rows and overflow. The 112 head rows had 57 with drops, zero violations, 112 FP64 margin proofs and 112 observed BF16 argmax matches. Synthetic skipped counts were 3053/4096, 11324/16384, 20533/32768. Maximum FP64 error was 1.30317e−6 (max bound ratio 0.001814 rounded up), maximum interpreted BF16 deviation from FP64 sparse was 0.012227 rounded up.

### Optional padded harness hook

With the keyword tensors from `architecture_v3.py` and `logit_accum_dtype="float32"`, `fused_sparse_gather_attn` returns just the attention tensor. Pass contiguous `[H,C,M,D]` K/V, prefix-valid masks `[H,C,M]`, caller-certified keep bits `[H,C]`, base rows `[H,B,D]` and matching additive biases. Each split skips rejected runs, binary-searches prefix lengths of kept runs, then directly streams surviving K/V and biases. Base rows always contribute. This hook assumes finite inputs and delegates the pruning proof to the caller, including any ALiBi. BF16 conversion of an FP64 bias can change logits. The outer harness may still cast the entire padded archive and restrict invocation to a registered override on pure NoPE heads. The performance model applies to the packed path.

Register the optional hook with `architecture_v3.register_sparse_gather_kernel(fused_sparse_gather_attn)` when using the companion harness contract. Its bias tensors must already match the inputs used to certify the selection. For the packed interface, append the current key and value before querying. Use one cache per independent sequence. Do not share a live cache across concurrent writers. Prefill and capacity changes are outside timed decode. An empty retained history still has the null row, so there is no all-masked softmax.

### What the verifier establishes

Let \(u=\mathrm{eps}_{64}\), \(L\) include null and live rows, \(D\) be the head width, and \(A_1=\max_i\sum_j|q_j k_{ij}|\). All products of two BF16 inputs are representable in FP64. The verifier uses \(b=4Du(1+A_1)\) for dot reduction, with row-local versions in the mass comparison. The log test includes additional subtraction slack and remains meaningful when evaluating a tiny omitted exponential directly would underflow. The real-arithmetic pruning theorem is independent of the FP64 comparison. For rows with drops the checked FP64 tolerance is rounded up from
\[
 \epsilon_{\mathrm{cert}}=2M\delta+M(8b+32Lu).
\]
The softmax Jacobian maps an infinity-norm perturbation of size b into an L1 change at most \(2b\), by summing \(p_i|h_i-\sum_j p_j h_j|\). The second term allows perturbations in both rows and length-dependent summation error. It assumes ordinary FP64 arithmetic and stable softmax. This numerical check relies on the math library’s accuracy. With zero drops the verifier checks identical inputs and requires zero difference. For an observed kernel result, the verifier first checks its distance to the selected FP64 output against the supplied arithmetic budget and adds that budget by the triangle inequality.

All 112 FP64 examples pass the top-two margin test. Adding the full BF16 test budget proves **87/112** by margin. The other 25 were checked by direct comparison and agreed. A counterexample to unconditional low-precision preservation uses \(q=(2^{20},1)\), \(k_1=(2^{20},0)\), \(k_2=(2^{20},10)\), with other coordinates zero and values the first two basis vectors. The two large scores differ by ten in FP64 but round to a tie in FP32 even at zero pruning. For a subsequent linear classifier W, a sufficient condition on its sparse logit gap is \(>2\|W\|_\infty\max_h\epsilon_h\), with the maximum absolute row sum as norm and any additional arithmetic error included. The entire model needs its own end-to-end check.

## What the sm_86 traffic model predicts

**Conditional estimates only.** `roofline.py` uses rational arithmetic until display. The Stage-2 device was a GA104M laptop (external GDDR6). “HBM traffic” means requested bytes at the kernel interface. Cache hits, spills, transaction rounding, sustained clocks, dispatch time and overlap require silicon measurements. SOP27 §A.T3 supplies the illustrative effective bandwidth \(B=300{,}000\) B/µs and gather efficiency \(\eta=0.85\).

### Training

For four layers, batch 16, four heads and 256 tokens there are 2,048 chunks at \(C=32,D=16\). Count each dense product by \(2mnk\) FLOPs. The coefficients of \((C^3,C^2D,CD^2)\) in MACs are \((8,4,3)\) forward, \((8,4,2)\) recomputation and \((0,8,6)\) reverse. Each chunk reads \(I=C(6D+8)\) bytes of BF16 QKV and FP32 g,β and writes \(Y=2CD\) of output and \(S=4D^2\) of checkpoints. Backward costs \(2I+Y+S\) including gradients. This counts whole tiles and excludes initial/final state traffic, packing, allocator work and extra reads. The resulting 3,590,324,224 GEMM FLOPs / 28,835,840 bytes give 124.51 FLOP/B. Elementwise work, synchronization, reductions, low occupancy and exponential costs must be reflected in the assumed effective FP32 product rate \(P\) in TFLOP/s.

Stage-2 seed 370 took 139.9939963421093 s for 56,102 examples, equivalent to \(t_0=39{,}925.56\) µs per 16 sequences. Keep its algorithmic 23,929,552,896 FLOPs/batch and its historical executed-work charge 25,530,728,448 separate. The latter permits a direct comparison with the quoted 0.64 TFLOP/s and does not estimate new hardware instructions. If HD occupied fraction \(f\) of old time and eight launches cost 5 µs each, use

\[
 t_3=(1-f)t_0+40+\max(3{,}590{,}324{,}224/(10^6 P),28{,}835{,}840/B)\quad [\mathrm{µs}].
\]

For \(P=2,f=0.75\), this gives 11.817 ms, **2.025 algorithmic TFLOP/s**, or **2.161 TFLOP/s** in fixed Stage-2 units. At \(P=2\), reaching 2 algorithmic TFLOP/s requires \(f\ge0.74629\). With \(f=0.5\) it gives 1.098, and with \(f=0.75,P=1\) it gives 1.758. The Stage-2 end-to-end benchmark does not identify \(f\) or \(P\).

### Decode

Let \(N\) be clustered history, \(d\) total KV width per layer, \(s\) fraction of **tokens** skipped, \(x=4dN/B\) µs for one dense historical BF16 KV pass. At fixed selector and split/merge overhead \(a=25\) µs including metadata, sparse wins over one dense layer iff \(x[1-(1-s)/\eta]>a\). There is no win for \(s\le1-\eta\). Otherwise the first winning integer length is \(\lfloor aB/(4d[1-(1-s)/\eta])\rfloor+1\). At \(s=0.5\) this is 35,575, 8,894 and 4,447 for \(d=128,512,1024\). Cluster counts do not determine \(s\). Stage-2 seed 370 skipped 51.57% of clusters and 46.39% of tokens on `fc_net_v2`, a different arm.

**The 4K measurement alone cannot establish the requested speedup.** Freezing \(1195.2/590.8\) and granting a full KV bottleneck with zero tax bounds the multiplier at \((1195.2/590.8)\eta/(1-s)=3.4391\) for \(s=0.5\). Instead, recompute both dense baselines at the same scale. For two equal 30M-parameter models streaming BF16 weights once and sharing 25 µs of residual work (including tail and state), set \(b=60{,}000{,}000/B+25\). Five dense, one dense and one sparse layer cost \(b+5x,\ b+x,\ b+a+x(1-s)/\eta\) respectively. Assume \(d=1024\), \(s=0.5\) with identical KV width across models.

| N | Five dense µs | One dense µs | Sparse µs | Sparse vs one dense | Sparse vs five dense |
|---|---:|---:|---:|---:|---:|
| 16,384 | 1,343.481 | 448.696 | 381.586 | 1.176× | **3.521×** |
| 32,768 | 2,461.962 | 672.392 | 513.172 | 1.310× | **4.798×** |

At 46.39% token skip these ratios vs five layers fall to 3.435× and 4.626×. With 50% skip but 800 µs of residual work they fall to 1.832× and 2.513×. More streamed weight bytes at fixed KV width dilute the gain. The favorable scenario requires new timing and per-head pruning data at each target scale.

### Packed traffic behind the overhead assumption

The three packed kernels issue logical requests for \(4D[K+H(1+L_{\rm live})]\) K/V bytes, counting retained historical rows K across H heads. For C clusters, S splits, head width D and R total visits to the gather loop, the additional logical bytes at positive δ are

\[
 H[4D+8C+5+8CD+4C+C+4(C+2)] +
 HS[2D+4+4C]+12R + 8HS(D+2)+2HD.
\]

The first term includes Q, the null key, offsets, status, four BF16 summaries, FP32 radii and the output mask and prefix. The next terms cover query and prefix reads per split, three indices per visit, partial writes and reads, and output. Disjoint intervals give \(R\le H(C+S)\) since each split boundary can duplicate at most one run. At H=32, D=32, C=128, S=32, 16K history, no live tail and 50% token skip, this is 33,558,528 K/V bytes and at most 2,058,656 additional bytes. The latter are included in the assumed 25 µs overhead. This logical accounting excludes prefill, live append, cache-line effects, compiler load reuse and memory-system transactions.

## Reproduction and audit

From this directory use the local venv. The files under `harness/` have their own owner and seal. This package reads the [Stage-2 data](../stage2_fcnet_v2/stage2_gpu_results.json) for the ledger and imports `step_gated_delta_rule` from the original architecture for comparison. It does not modify either.

```bash
export CUDA_VISIBLE_DEVICES=""
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
"$PY" -I -B test_stage3_kernels_cpu.py
"$PY" -I -O -B test_stage3_kernels_cpu.py
"$PY" -I -B -W error test_stage3_kernels_cpu.py
sha256sum --check SHA256SUMS
```

All modes produced [the same JSON](CPU_RESULTS.json). The parent parses the sources and explicitly compiles to `GPUTarget("cuda",86,32)` without loading the binaries. A child in `TRITON_INTERPRET=1` runs the actual JIT functions on CPU tensors and exercises the custom autograd wrapper, masking, noncontiguous views, state-only losses, causal prefix invariance, sparse splits, poisoned dropped rows and tail overflow. Neither process initializes CUDA. Inductor can log that the CUDA runtime is unavailable during CPU compilation.

`hd_cpu_checks.py` compares the recurrent autograd oracle to the original streaming step, tensor WY, manually derived token adjoint and a CPU FP64 evaluation of the actual JIT Python bodies. The last test substitutes CPU primitives in a private function namespace and checks masked addresses and overlapping writes. It checks formulas independently of the FP32 interpreter. Cases include a full `16×256×4×16` batch, partial chunks, grouped heads, g=−1000, zero keys and queries, and repeated keys with β approaching 2. The main VJP tests use unit-norm cotangents, with additional unnormalized optional-state probes. The eight-point central difference uses offsets ±1 through ±4, weights \(4/5,-1/5,4/105,-1/280\) on opposite pairs and \(h=2^{-7}\). It covers all 26 coordinates of a short problem plus six directions across a chunk boundary with unnormalized cotangents.

| FP64 check | Peak absolute error, rounded up |
|---|---:|
| WY output / final state | 4.841e−14 / 1.240e−13 |
| Pairwise analytical gradients, including JIT formulas | 2.274e−13 |
| Inductor forward and backward | 5.774e−15 |
| Coordinate / directional finite differences | 6.973e−14 / 2.472e−13 |

The \(10^{-12}\) threshold applies to these FP64 fixtures. Interpreter errors for **stored** FP32 and BF16 HD outputs and gradients reached 9.525e−6 and 0.02693 respectively. The separate interpreter check uses absolute tolerance 3e−5 plus relative tolerance 3e−5 for FP32 or 0.008 for BF16. The packed sparse interpreter results use stored BF16 inputs and the per-head arithmetic check above. For the preselected hook the maximum difference from independently gathered FP64 attention was 0.003845 with BF16 inputs, 1.592e−7 with FP32 inputs and 8.882e−16 with FP64 inputs, rounded up.

### Remaining silicon checks

1. Seal the exact audited files. Recheck Stage-2 streaming and FP64 recurrent parity on the intended projections and gates. Check mixed-precision forward, every input gradient, state losses, prefix causality, odd tails and graph replay on sm_86 before timing.
2. Verify every live sparse decision against the original cache rows, count actual retained tokens by head, check per-head and vocabulary argmax separately, and include the selector, append and merge in timed decode. Compare the same graph protocol and weights at 4K, 16K and 32K.
3. Measure the original HD time fraction, training examples/s, both FLOP ledgers, kernel resources, bank conflicts and external reads. Refit the model with measured bandwidth, gather efficiency and overhead. The CPU results leave performance and end-to-end quality open.
