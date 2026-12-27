# WD-CSD decode on SM86

## Reproduction

Run from this directory with the offline cache and the project's GPU virtual environment.
The supplied wrapper serializes GPU jobs with the local heavy pool and checks GPU processes
and memory after the worker exits. A failure in a GPU worker invalidates that run.

```bash
set -e
export HF_HUB_OFFLINE=1
./gpu.sh verify_wd_csd.py --gpu
./gpu.sh verify_wd_csd.py --stress
./gpu.sh real.py
./gpu.sh bench.py
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B report.py
sha256sum -c SHA256SUMS
```

The two intermediate steps write local tensors and measurement records in
`../replays`. No weights or activations are needed to read the sealed results.
The report runs the rational CPU tests in all three requested interpreter modes.
Running `bench.py` with a case such as `cluster-32768` repeats just that row.

## Using the kernel

```python
# C-contiguous CUDA tensors, same dtype. q [B,Hq,1,D], k,v [B,Hkv,capacity,D].
from triton_wd_csd_attn import Plan
p = Plan(k, v, q.shape[1], length=t, grouped=True)
out = p.decode(q)  # FP32, borrowed until next decode
# After filling k[:,:,t] and v[:,:,t] with the next token
next_out = p.decode(next_q, length=t+1)
```

The caller supplies finite FP16/BF16 tensors with component magnitudes at most 65536,
the current CUDA device set to their device and an integer valid length. This is an
inference API. The KV prefix and plan buffers must remain unchanged except for appends.
Rebuild after edits to earlier blocks. BOS protection retains block zero. The window
retains every block intersecting the most recent 128 tokens. There is no routing,
cache quantization, causal future, padding between valid tokens or positional bias.
The model passes post-RoPE queries and keys in their original scale.

The fixed block size C is 32 or 64. Computing the true maximum distance around the
new mean requires revisiting the current block. This costs O(CD) per appended token,
constant in context length. There is no running-radius shortcut. The persistent index
has one FP32 mean vector and two FP32 scalars per KV block. Other buffers are query
scratch. The GPU computes exact maximum reductions on rounded FP32 inputs, with outward
allowances for numerical error. The radius is a guarded maximum around the stored
centroid, not a bit-exact representation of a real square root.

## Certificate

For each head use scores s_j = q·k_j / √D. Write c_m = q·μ_m / √D and
u_m = c_m + ‖q‖ r_m / √D. Cauchy–Schwarz gives s_j ≤ u_m in block m.
The mean score cannot exceed the highest score in that block, so
L = max(s_0, max_m c_m) ≤ max_j s_j. Token zero is a witness under both BOS policies.
Drop only blocks with u_m < L − τ, subject to protection. A global maximizer
is always kept. Every token within τ of its score survives too. This statement
does not guarantee retention of an arbitrary semantically relevant token.

Let Z_A and Z_R denote kept and removed softmax partition sums. With n_m valid
tokens per block and V the largest value norm, we have

    Z_A ≥ exp(L)
    Z_R/Z_A ≤ ρ = Σ_removed n_m exp(u_m − L) ≤ C · (# removed blocks) · exp(−τ)
    ‖o_A − o‖₂ ≤ 2 V · ρ/(1+ρ) ≤ 2 V · min(1, C · (# removed blocks) · exp(−τ)).

The output is a convex mixture of kept and removed outputs, each of norm at most V.
The final inequality is the inexpensive device certificate `p.cert`. It holds per
head for the exact softmax of the supplied tensors. The independent oracle also
checks the tighter expression. Taking the GQA union can only decrease the bound on
removed mass. The per-head pre-union certificate remains valid. This is an absolute
attention error bound. It gives no guarantee on model logits or perplexity.

For FP32 reductions let u = 2⁻²⁴ and γ_n = nu/(1−nu). Even sequential summation
has γ_130 < 8e−6 and γ_66 < 4e−6. The mean vector error is bounded by γ_66 times
the maximum key norm, at most ‖stored mean‖ + stored-ball radius before rounding.
The subtraction, square, sum and root in each norm have relative error below 2e−5
in the normal range. We inflate radius and value norms by that fraction plus 1e−15.
The screen expands scores in both directions by 1e−4 times
(1 + ‖q‖(‖stored mean‖+radius)/√D), covering mean, dot, norm, scaling and addition
errors by the triangle inequality. The absolute terms cover tiny underflows in
the stated range. The comparison adds another 1e−5(1+|L|+τ) on the keep side.
The FP64 oracle directly checks actual maxima against both recomputed and device
upper bounds, lower anchors, the margin, compaction and restricted outputs.

There are two distinct error sources. The mathematical certificate covers truncation.
To test actual floating-point outputs, the oracle additionally requires kernel
roundoff against the retained FP64 result to be ≤ (1+V) times 1e−4 for scalar
decode or 0.006 for grouped tensor cores. These numerical budgets are empirical
acceptance limits. The oracle checks total error against the sum of device certificate
and numerical budget. No general proof of GPU exp or tensor-core rounding is claimed.

## Implementation and prior work

The v5.1 mean anchor and split softmax from
`../wd_csd_triton_decode/v5_1_gqa_union/wd_csd_v5_1_triton.py` and the independent
block checks in `../arch_genesis_v4_gpu_scale/cdqi_1m_sparse.py` informed this implementation.
CDQI used sorted clusters, a box/ball intersection, a pivot and margin 6.5.
Here contiguous C=64 blocks and τ=18 are fixed for all performance comparisons.
A different margin or block geometry changes attainable sparsity.

The default per-head path fuses screening and prefix-scan compaction in one kernel.
The grouped variant emits per-head flags, then compacts their union in one additional
GPU kernel. `count` is per head before union. Grouped `idx` and `union_count` are
per KV head. Both variants use split online softmax and a final reduction of
partial maxima, masses and unnormalized numerators. Empty splits have zero mass.
Grouped decode pads G to 16 for tensor cores, computing QK and weighted V products
with FP32 accumulation. Online maxima, weights, mass and numerators use FP32.
Weights are cast to V's dtype for the grouped tensor-core product. Scalar mode
keeps weights in FP32. Dense Triton uses identical tiling and arithmetic, bypasses
all metadata work and walks all indices in order.

## Measurements and scope

All timing comparisons use the grouped variant. Every arm uses a warmed CUDA graph
with fixed GPU inputs, including PyTorch native GQA SDPA. Backend selection is read
from PyTorch's fused SDP selector. One replay processes every sampled model layer in order or 16 synthetic steps.
Numbers divide by the number of layers, yielding a per-layer single-token attention
step. Timings include GPU execution, replay submission, amortized synchronization,
tail metadata refresh, screening, compaction, gather, certificate and merge for
sparse calls. The cold arm rebuilds all metadata every step and then decodes with
BOS protection. It still reuses allocated buffers. Graph capture, compilation,
KV projection, cache writes, initial prefill and offline validation are excluded.
Fixed-query throughput is sensitive to L2 reuse, especially with sparse blocks.
These are attention measurements, not model generation times.

Each arm gets a warmup and a synchronized measurement interval of at least 1.3 s.
The sampler polls NVML board power on a 10 ms schedule, timestamps readings,
clips the piecewise linear trace to the timed interval and integrates by trapezoids.
Raw points are [seconds relative to start, watts]. Power is gross GPU board power.
The sensor may update much more slowly than the poll rate. There is one interval per
arm with rotated order, no control of concurrent CPU load, temperature, fans or boost,
and no uncertainty estimate. Treat small differences cautiously.
**UNCONTROLLED_LAPTOP_NOT_CLAIMED**

Real inputs use the WikiText-2 raw test split joined by newlines with an explicit
model BOS. Each length starts with dense causal BF16 prefill and scores the last
32 next-token targets with teacher forcing through every layer. Each branch updates
its own cache. Relative L2 and cosine compare BF16 attention to SDPA on the same
branch inputs, averaged over layers and positions. Logit error, KL(dense ‖ branch),
top-1 and PPL compare full trajectories. The overlapping text prefixes and small
target counts limit generalization. Timings replay the final dense-branch QKV at
all layers. The FP64 oracle checks those and each branch's last position, not every
intermediate token. Forced removal of the first four tokens is a separate FP64
attention ablation. Disabling mandatory protection still allows the screen to keep BOS.

Synthetic clustered data deliberately aligns roughly one block in twenty with a
shared query direction. Keys are approximately unit length after BF16 conversion.
Needle cases include a weaker decoy and a value marker. The opposite case reverses
the rest of the needle block. Retrieval requires a correct score argmax, retention
and marker output above 0.99. Trials within one GQA group share keys.

### Boundary checks

The stress suite sets one BOS score to 18.125 and the rest to zero. Opposing unit
values make the truncation error approach the bound, and the test requires at
least 85% of it. A second run puts the score at exactly 18 and requires strict
tie retention. Reversing one sibling query tests the GQA union. Moving a strong
cluster to the tail tests that switching BOS protection actually changes selection
when the first block is safe to discard. All these checks run on both paths.

To read the JSON, use `timing[].checks` for actual and ideal per-head sparsity on
the timed inputs. Ideal means the maximum allowed by this strict margin rule
using exact block maxima before union. The CSV wall rows use `on` and `off` for
the two WD-CSD policies. Ratios divide the reference measurement by WD-CSD's.
The `teacher_forced` array includes both grouped and per-head runs. Verification
counts refer to audit calls, so repeated inputs across arms count more than once.
