# LPI-299 · Live flow telemetry for Raz

**Use the replay for the first 3D prototype.** Bind geometry once by model and revision, then index by zero-based layer and local head, neuron or mode ID. A frame holds a prefill sequence. In the compact replay each field has a singleton time axis at `position` (the last input token), while `tokens` gives the entire source sequence for the arcs. Each replay includes all heads, eight of the 64 strongest neurons, all four modes per projection and a separate ablation. Five significant digits keep the file small. Use full precision measurements for validation.

## What the three prompts reveal

- **France.** Paris first leads at L28 (68.152%), loses to “the” at L29 and holds from L30, finishing at 20.323%. Removing L26 H10 changes L28 to “the” and cuts its margin by 1.8826. Paris recovers at L31 even though the residual difference grows from 127.36 to 256.25 and the final margin increases by 0.053988. Positive DLA alone cannot establish necessity.
- **Algebra.** A question mark with leading space wins L27–28, then a bare question mark wins L29–30. Only L31 switches to a space (26.348%). This next-token trace does not establish whether the model solves for 5. Gain stays negative throughout L2–23, bottoms at −0.45878 on L17, then turns positive at L24.
- **Horse.** “door” leads at L27 (47.344%), gives way to a hyphen then commas, and returns at L31 (28.162%). The strongest damping occurs well before this late competition at L20 (−0.70712). L0 amplifies across all three prompts with gains +2.549, +2.2467 and +1.137 respectively.

## CPU and wire budgets

SmolLM2-360M, standard LlamaForCausalLM, eager attention, FP32 weights and activations, no KV cache. Batch one, four CPU threads on i9-11900H. Measurements cover 5, 15 and 6 input tokens. Each latency is the sum of three prompt medians (three warm timed passes each) divided by 26. Overhead is incremental over unhooked forward. Serialization is timed separately once per prompt per format. These are amortized prefill costs, not single-token autoregressive latencies. No network, disk, tokenizer, geometry or GUI time is included.

Baseline **18.867 ms/token**. The small reversal between Z0 and Z1 is within run variability. Each wire column shows mean bytes/token including amortized headers. Divide by 1,000 for decimal KB.

Zoom | ms/token | added ms | dense | JSON | ΔFP16 | ΔINT8 | ΔINT8 MB/s at 60 tokens/s
---|---:|---:|---:|---:|---:|---:|---:
0 | 102.070 | 83.203 | 6785343.31 | 9396.27 | 1517.92 | 1118.31 | 0.067
1 | 101.400 | 82.533 | 8668894.12 | 76156.81 | 14021.00 | 10270.38 | 0.616
2 | 135.040 | 116.173 | 10018728.77 | 202503.12 | 41982.58 | 32675.85 | 1.961
3 | 216.196 | 197.329 | 16433467.73 | 203366.77 | 42249.62 | 32882.54 | 1.973

Zoom | dense elements for T=5 / 15 / 6 | total bytes for dense / JSON / FP16 / INT8 | encoding ms/token in same order
---|---|---|---
0 | 8481600 / 25444800 / 10177920 | 176418926 / 244303 / 39466 / 29076 | 1.579 / 0.209 / 0.085 / 0.064
1 | 10821600 / 32536800 / 12988800 | 225391247 / 1980077 / 364546 / 267030 | 1.874 / 1.671 / 0.146 / 0.110
2 | 12508820 / 37598460 / 15013464 | 260486948 / 5265081 / 1091547 / 849572 | 2.068 / 4.941 / 0.271 / 0.204
3 | 20527220 / 61653660 / 24635544 | 427270161 / 5287536 / 1098490 / 854946 | 1.665 / 10.954 / 0.277 / 0.210

A 60 Hz display has 16.67 ms per tick. Decouple display from inference, timestamp arrivals and animate the last measured path between arrivals. Keep generated transitions visually distinct from measured samples. Consider sending only the newest position and computing a selected subset of logit lenses when scrubbing. The current run computes every vocabulary entry at every layer and position.

## Seven lenses and index conventions

1. **Geometry.** Each of 32 layers stores 15 head points from centered flattened output blocks (15 × 61,440), 2,560 neuron points from centered down columns (2,560 × 960), and octant IDs with positive x/y/z bits 1/2/4. Coordinates are PCA scores. Seven matrices in q,k,v,o,gate,up,down order have output × input shapes 960×960, 320×960, 320×960, 960×960, 2560×960 twice and 960×2560. Each has four approximate leading triplets via seeded randomized SVD (299, width 16, five power steps), signs fixed by largest right loading. Filament xyz sums σu over output coordinates grouped modulo three. Energy is top-four squared mass over full Frobenius mass. Stable rank is the effective dimension ‖W‖²F/σ₁² using the estimated leading singular value. Angles in radians compare adjacent right subspaces, empty at layer zero. PCA axes are local, so use separated layers and explicit links to trace movement. The binary basis cache is internal.
2. **Trajectory.** The block input h receives a then m. Residual and turn use the post-block vector and its cosine to h. Alignment compares the two writes. Apply the model's final RMSNorm and tied unembedding to each endpoint. Top IDs and probabilities descend together. Entropy and KL use natural logs over all 49,152 entries, with embedding state as the first predecessor. Margin is first minus second raw logit.
3. **Heads.** Split the actual pre-output activation into 15 chunks of 64, then apply corresponding output columns. Signed is the dot with unit post-block residual. DLA uses the tied embedding of the final argmax at that position, without norm correction. Entropy covers every source. Source IDs and edge weights pair along the last axis, target equals time index. Discard zero-weight causal padding. Color arcs by DLA sign and vary width by probability.
4. **SwiGLU.** The hook exposes g, SiLU(g), up value v and product z. Activity is nonzero count, absolute Gini, Pearson kurtosis and top ceil(1%) share of absolute mass. Neurons sort by |z| and firing retains sign. Gain order is total, gate, value. Compare post-attention RMSNorm at h+a and h. With s = SiLU(g), project a through downᵀ once, then contract with Δs·v₁+s₀·Δv for total and Δs·mean(v), mean(s)·Δv for the symmetric split. Divide by squared attention norm. Pairwise compensated summation controls cancellation. Negative gain indicates opposition along a, not necessarily a decrease in total residual length.
5. **Filaments.** Columns select the eight largest |zⱼ|‖down[:,j]‖. Push includes the firing sign, cosine uses the unsigned column direction against the predicted token embedding. Multiply the two for signed logit contribution. Modes store σ times the right-vector dot with the actual projection input, including concatenated head outputs for o and z for down. Animate signed brightness on each local filament.
6. **Graph.** Each head emits its two strongest octants by summed absolute gate and up projections over the 64 active neurons. Two next-layer links rank the sum of query and grouped-key projection norms of the head write, repeating each KV head three times. The last layer has no outgoing depth links. These scores omit normalization derivatives, positional rotation and attention competition. Show them as candidate connections, not causal effects.
7. **Shockwave.** Choose the strongest positive-direction DLA at the last position across layers and heads. Zero that head's pre-output chunk at every position in a cloned tensor for one second pass. Record endpoint difference norm, alternative minus original top-two margin, and alternative winner against original top ID. The margin can compare different winners. Overlay these measured deltas on the geometry when a head is selected.

## Data contract and reproduction

The table gives exact logical wire dimensions for all three inputs. T denotes 5, 15 or 6. Multiply each coefficient by T for the element count, including another T for dense arcs. The raw measurements file lists each concrete shape, trial time and byte count. Native index tensors are int64 before packing.

First zoom | fields | shape | elements | wire type
---|---|---|---|---
0 | residual, attention, mlp, turn, alignment, entropy, margin, kl | 32 × T | 32T | FP32
0 | top | 32 × T × 5 | 160T | INT32
0 | prob | 32 × T × 5 | 160T | FP32
0 | input, end, a, m | 32 × T × 960 | 30720T | FP32
0 | logits | 32 × T × 49152 | 1572864T | FP32
1 | headNorm, signed, dla, headEntropy | 32 × T × 15 | 480T | FP32
1 | edgeWeight | 32 × T × 15 × 3 | 1440T | FP32
1 | source | 32 × T × 15 × 3 | 1440T | INT32
1 | writes | 32 × T × 15 × 960 | 460800T | FP32
1 | arcs | 32 × T × 15 × T | 480T² | FP32
2 | gain | 32 × T × 3 | 96T | FP32
2 | activity | 32 × T × 4 | 128T | FP32
2 | neurons | 32 × T × 64 | 2048T | INT32
2 | firing | 32 × T × 64 | 2048T | FP32
2 | columns | 32 × T × 8 | 256T | INT32
2 | push, cosine | 32 × T × 8 | 256T | FP32
2 | modes | 32 × T × 7 × 4 | 896T | FP32
2 | clusterWeight | 32 × T × 15 × 2 | 960T | FP32
2 | clusterId | 32 × T × 15 × 2 | 960T | INT32
2 | nextWeight | 31 × T × 15 × 2 | 930T | FP32
2 | nextHead | 31 × T × 15 × 2 | 930T | INT32
2 | g, s, v, z | 32 × T × 2560 | 81920T | FP32
3 | deltaNorm, deltaMargin | 32 × T | 32T | FP32
3 | altTop | 32 × T | 32T | INT32
3 | delta | 32 × T × 960 | 30720T | FP32
3 | altLogits | 32 × T × 49152 | 1572864T | FP32

Dense adds raw tensors to the sparse fields. Sparse JSON retains full numeric precision and all positions in the benchmark. Binary starts with little-endian uint32 JSON header length and compact UTF-8 header, followed by fields in header insertion order, contiguous row-major. Each field describes shape, NumPy-style little-endian scalar code and scale. Integer IDs are absolute int32. Dense floats are absolute FP32. Sparse floating fields start with an absolute value and then first differences along time, stored as FP16 or symmetric INT8 scaled per field over the packet. Decode by multiplying by scale and cumulatively summing on axis one. INT8 can erase small changes and accumulate error. Reserve it for display. Sizes include headers and exclude WebSocket framing, TLS and compression.

**MoE extension.** A router hook adapter supplies per-token routerLogits [T,E], expertIds [T,k], routerMargin [T] (kth minus next score) and optional boxRadius [T]. Under a certified uniform bound B on pairwise gap changes per unit input infinity norm, perturbations strictly below margin/B preserve the selected set. Omit radius without a bound. For affine routers the maximum pairwise row L1 distance suffices. The JSON fields are optional per layer. Binary packing currently assumes a contiguous prefix of layers for each field. A mixed model needs padding or JSON. Expert-specific instrumentation and a model adapter would still be needed for a real MoE run.

**Checks.** The ordered FP32 replay of all writes agrees exactly with the final pre-norm endpoint. Its normalized state and lens logits match the model bit for bit, including the unhooked baseline. Summing the same FP32 writes in FP64 gives a maximum absolute difference of 0.001129433512687683 against sequential FP32. Splitting head GEMMs changes rounding by at most 3.814697265625e-05. W6-B absolute gain closure maxima were 3.814697265625e-06 in FP32 and 7.105427357601002e-15 in FP64. The double check promotes captured operands for the decomposition, without rerunning the model in double.

Model revision f8027fd0eaeea54caa13c31d31b9fdc459c38b49 has 361,821,120 parameters. Load including tokenizer after imports took 1.859 s. An initial benchmark exceeded the host limit at 3,611,664 KiB while assembling dense buffers. The corrected benchmark streams the dense payload by field and layer and peaked at 2,919,104 KiB. All reported budgets use the corrected run.

Run from this folder with the cached snapshot available. The first command rebuilds geometry if desired. Benchmarking loads the cache or creates it when absent. Verification compares replay bytes and runs the arithmetic checks in each interpreter mode.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1
export MALLOC_TRIM_THRESHOLD_=131072 MALLOC_ARENA_MAX=2
P="$HOME/.venvs/aletheia-gpu/bin/python3"
"$P" -I -B telemetry_engine.py
"$P" -I -B bench_telemetry_formats.py
"$P" -I -O -B verify_telemetry.py
"$P" -I -B -W error verify_telemetry.py
```
