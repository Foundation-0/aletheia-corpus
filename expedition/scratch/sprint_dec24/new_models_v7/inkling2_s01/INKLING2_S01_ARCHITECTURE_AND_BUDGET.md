# Inkling‑2‑Mini S‑01 architecture and 8 GiB budget

## Live results for LPI‑352 and LPI‑353

**KILL for the 16-expert resident build.** The RTX 3080 Laptop GPU decoded at **6.837 tok/s** against a minimum of 10. The slice stayed resident, beat both Python nulls and passed the A3 prefix test. Python PPL still rose from 1.66 to 4.51 and prose PPL rose from 9.95 to 1,624.87, worse than both prose nulls. Hybrid preserved full-model quality at 2.032 tok/s. No model was staged.

### Held-out next-token quality

The [fixed corpus](s01_corpus.json) contains three Python and three prose texts for calibration, then three new texts per domain for evaluation. There were 213 and 169 calibration predictions and zero shared token eight-grams across the split. Each text starts independently, with no added special tokens. Teacher forcing scores every successor using the unpadded 200,058-way distribution. NLL is token-weighted in nats and PPL is its exponential.

| Arm | Python NLL • 206 tokens | Python PPL | Prose NLL • 159 tokens | Prose PPL |
|---|---:|---:|---:|---:|
| All cold | 0.509287 | 1.664104 | 2.297509 | 9.949363 |
| Hybrid | 0.509287 | 1.664104 | 2.297509 | 9.949363 |
| S‑01 | 1.505837 | 4.507925 | 7.393181 | 1,624.867029 |
| Random | 4.603474 | 99.830502 | 7.177946 | 1,310.214336 |
| Magnitude | 4.658185 | 105.444547 | 7.054282 | 1,157.806393 |
| S‑01 with A3 | 1.508014 | 4.517750 | 7.396140 | 1,629.681231 |

The all-cold and hybrid runs matched all 73,021,170 held-out FP32 logits by SHA-256 over each domain and all per-token losses exactly. A second guarded replay of prefill and 16 cached steps matched all 3,400,986 last-position logits by per-step SHA-256 and reproduced every benchmark token. The slice's Python NLL differences were -3.097637 against random, -3.152348 against magnitude and **+0.996550 against hybrid**. Its prose penalty against hybrid was +5.095673 nats. One fixed random draw and six held-out texts give a small falsification test. There is no significance or generalization claim.

### Router concentration on full-model paths

Entropy is over expert hit frequencies among the eight choices, with a maximum of 7 bits. The first four statistics average physical layers equally, pooling passes within each layer. The final column weights all 48 applications equally. The best 16 in each row are a descriptive upper bound on coverage for that split. Only the calibration ranking determines the deployed mask.

| Split | Entropy, bits | Top 8 | Best 16 | S‑01 mass | S‑01 hit share across passes |
|---|---:|---:|---:|---:|---:|
| Calibration Python | 5.74270 | 36.657% | 54.455% | 58.191% | 56.406% |
| Calibration prose | 5.56715 | 39.617% | 59.554% | 8.836% | 12.163% |
| Held-out Python | 5.76067 | 34.643% | 53.122% | 52.277% | 49.258% |
| Held-out prose | 5.62398 | 38.157% | 57.757% | 8.197% | 11.648% |

On held-out Python the full router touched 76–124 IDs per physical layer. The functional mask missed 50.74% of these route events. Successive loop passes can choose different IDs. These are pre-pruning traces, so the measured NLL includes further route changes after pruning.

### Measured generation and energy

One B=1 prefill of the first 32 tokens of the first held-out Python text precedes 16 greedy cached steps per arm. Prefill includes the first argmax. Decode counts 16 additional steps with no early EOS stop. The prompt is identical and each arm feeds back its own predictions. Rates use synchronized wall time. These short measurements include Python dispatch, eager fallback convolutions, and host routing decisions. Scoring timings include logit hashing and are separate.

| Arm | Phase | tok/s | Avg W | J/tok | tok/J | Wh | Max °C | NVML peak GiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Hybrid | prefill | 6.35154 | 25.057 | 3.94496 | 0.25349 | 0.0350663 | 60 | 5.31146 |
| Hybrid | decode | 2.03153 | 28.553 | 14.05470 | 0.07115 | 0.0624653 | 61 | 5.31732 |
| S‑01 | prefill | 123.87326 | 59.174 | 0.47770 | 2.09337 | 0.0042462 | 64 | 5.31146 |
| S‑01 | decode | 6.83729 | 50.506 | 7.38688 | 0.13538 | 0.0328306 | 64 | 5.31537 |
| Random | prefill | 171.77828 | 53.170 | 0.30953 | 3.23072 | 0.0027514 | 66 | 5.29193 |
| Random | decode | 7.61904 | 47.497 | 6.23404 | 0.16041 | 0.0277068 | 65 | 5.29779 |
| Magnitude | prefill | 180.81876 | 52.706 | 0.29148 | 3.43073 | 0.0025910 | 66 | 5.29388 |
| Magnitude | decode | 7.88580 | 47.800 | 6.06150 | 0.16498 | 0.0269400 | 66 | 5.29779 |

The hybrid decode copied 13,003,252,912 bytes across 2,694 misses. All resident arms copied zero expert bytes during scoring and generation. Preloading each 384-ID mask cost 1,958,810,624 bytes.

| Arm across measured phases | Max allocated B | Max reserved B | Max NVML used B | NVML GiB |
|---|---:|---:|---:|---:|
| Hybrid | 5,412,933,632 | 5,486,149,632 | 5,709,430,784 | 5.317322 |
| S‑01 | 5,404,722,176 | 5,484,052,480 | 5,707,333,632 | 5.315369 |
| S‑01 with A3 | 5,468,742,144 | 5,588,910,080 | 5,812,191,232 | 5.413025 |
| Random | 5,404,722,176 | 5,465,178,112 | 5,688,459,264 | 5.297791 |
| Magnitude | 5,404,722,176 | 5,465,178,112 | 5,688,459,264 | 5.297791 |

NVML v2 reports 312,737,792 firmware/driver bytes separately. The main run peaked at **5,812,191,232 used bytes (5.413025 GiB)**. From model construction through measurement and initial JSON flush, 6,945 board samples over 176.761 seconds averaged 28.239 W and integrated to 1.386549 Wh by the trapezoidal rule. Temperature started at 59 °C, peaked at 67 °C and ended at 66 °C. This window excludes input hashing, teardown and the separate cached replay. Laptop fan curve, ambient conditions, prior load, power limits and NVML sensor lag affect results. Short prefill estimates are particularly noisy. Board telemetry excludes CPU and disk energy.

### Causality, position scaling and integrity

- Across 96 modules, the four A3 test forwards invoked 704 static and 64 dynamic convolutions. Changing the last 16 IDs at fixed length 32 on one Python and one prose input changed **0 of 6,401,856 prefix logits**. Maximum absolute change was 0.0. Over six million suffix logits changed. A3 uses per-token, per-row signed 16-bit fake quantization at the convolution input. This tests suffix sensitivity within A3. A3 itself changed Python NLL by +0.002177.
- The multiplicative native scale with floor 8,192 and alpha 0.1 agreed exactly in CPU FP32 across all 1,048,576 positions. At zero-based positions 8,191 and 8,192 it was 1 and 1.0000121593475342. The additive relative-distance LogPower-Pos variant fails equivalence, e.g. lag one contributes zero bias while the native scale at the floor is one. No positional operator was replaced.
- The shared [verdict](INKLING2_LIVE_VERDICT.json) records input, source and logit hashes, masks, per-token losses, per-layer and per-application histograms, telemetry and cleanup. The [independent receipt verifier](verify_live_verdict.py) recomputes selection, entropy, coverage, loss, energy, and gates. All three exact-Q modes matched the archived 935 bytes, SHA-256 `16aeada41f725840e23cbde997b7f2619bdfeffaf2689ee4c227630004177c17`.
- Both guarded processes released all PyTorch allocations before exiting. Post-exit device use was 2 MiB for the main run and 2 MiB for replay. No release was staged. No weight file was created in the project. The wider expedition tree already contained 236 weight-format candidates, including unrelated weights, fixtures and vocabularies. Their path, byte size and modification-time inventories matched before and after the benchmark.

## Cached checkpoint

The payload-bearing local revision is `c9d028302cd0f035fdf8e7e91f089a4ce94d2195`. The local `refs/main` points to `5703cc202c340ac1bfcaa761345d5fd4cfc1d21c`, which has the index and config but lacks the weight blob. The selected index and main safetensors header agree on all 1,244 keys and **19,525,870,752 payload bytes**. The main file is **19,526,019,168 bytes** with its header. The separate 54-tensor MTP file contributes **635,795,744 payload bytes** plus **5,672 header bytes**. The two files total **20,161,820,584 bytes (18.7772 GiB)** on disk. The 18.805 GiB inventory figure exceeds the two tensor files alone. The loader audited the header and index and verified the entire main shard against SHA-256 `65e60f51aa1284d4fb022584908c315270334d991828bb774af60584523539d1`. The separate MTP sidecar and all vision weights are excluded from inference.

Logical counts expand packed FP4 nibbles and exclude expert format auxiliaries. Router corrections, attention clipping scales, and other small checkpoint tensors are included as logical weights in their corresponding rows.

| Stored component | Outer 12 layers, logical values | Outer payload B | Core 12 layers, logical values | Core payload B |
|---|---:|---:|---:|---:|
| Attention, projections, relative-position terms and sinks | 322,945,536 | 645,891,072 | 322,945,536 | 645,891,072 |
| Sconv taps and dynamic tap projections | 614,400 | 1,228,800 | 614,400 | 1,228,800 |
| Router weights and score corrections | 3,540,480 | 7,084,032 | 3,540,480 | 7,084,032 |
| Layer norms | 64,512 | 129,024 | 64,512 | 129,024 |
| Loop controllers | 0 | 0 | 28,311,552 | 56,623,104 |
| Expert weights | 12,230,590,464 | 8,153,726,976 | 12,230,590,464 | 6,115,295,232 |
| Expert format auxiliaries | — | 637,018,176 | — | 764,424,288 |
| **Total** | **12,557,755,392** | **9,445,078,080** | **12,586,066,944** | **7,590,675,552** |

| Global component | Logical values | Payload B |
|---|---:|---:|
| Embedding, BF16 `[201024,2304]` | 463,159,296 | 926,318,592 |
| Untied LM head, same stored shape | 463,159,296 | 926,318,592 |
| Global norms and residual/message queries | 244,224 | 967,680 |
| Vision tower and projector, outside text run | 318,256,128 | 636,512,256 |
| **All indexed text** | **26,070,385,152** | **18,889,358,496** |

The two FP32 cross-pass query arrays contain 55,296 values each, with a combined payload of **442,368 bytes**. The loader merges them into one `[12,4,2304]` tensor. The live head retains 200,058 rows, removing 4,451,328 bytes from the source head and using 921,867,264 bytes. BF16 plus FP32 non-expert source payload totals 3,218,893,824 bytes before runtime casts and head truncation.

### Loops, routing and attention

- Outer layer IDs are 0–5 and 18–23. The core is 6–17 with three applications per layer and one stored copy. The 48 total applications are 40 sliding and eight full. The full physical IDs are 5, 11, 17, 23. The local window is 1,024.
- Each of 128 experts has 7,962,624 weights, comprising 5,308,416 gate/up and 2,654,208 down. Eight selections use 63,700,992 expert weights per application. There are no shared experts. A router stores `[128,2304]` weights and 128 score corrections for 295,040 values and 590,336 source bytes per physical layer. The live router uses FP32 throughout.
- The exact text count with eight expert slots per distinct layer is **3,138,028,032** (1,609,204,224 non-expert plus 1,528,823,808 expert). Counting core weights at each application gives **5,377,804,800** (2,320,157,184 non-expert plus 3,057,647,616 expert), the convention behind 5.4B. These counts use the padded checkpoint head and count global tables once. Different token/pass selections can touch different IDs even in a single decode step. Counting eight slots per layer does not identify a stable eight-expert resident set. Applying 4.5 bits to 5.4B also conflates compute and storage and omits the preserved precision and cache costs.
- The 96 physical sconv modules have four causal taps. The split is **88 static and eight dynamic**. All layers have two hidden-width static sconv modules. The 20 sliding layers have two more static K/V modules, while the four full layers use dynamic K/V taps. The builder tests row-local Q1.15 A3 fake quantization on the sconv input only. Tap weights, state and masks keep their native representation. The cache enforces width four. A synthetic dynamic-convolution check compares sequential and full-prefix execution within floating-point tolerance. The separate live test compares full-model prefix logits exactly.
- Full-attention query and relative-position states use the native fixed scale `1 + 0.1 ln(max((p+1)/8192, 1))` at zero-based query position `p`. Arithmetic introduces zero trainable scalars. The query/key L2 clip threshold is 22.627416997969522. LogPower-Pos uses an additive relative-distance log bias, with lag zero treated as lag two. The two operators have different arguments, algebra, and behavior. The builder checks both and preserves native scaling.

### Existing staging

H1 covered only L0–L1, with 796,209,664 bytes of expert wire and 2,774,085,632 bytes archived peak RSS. FormA v2 already has a text-only loader, packed experts, HYST2, and a pinned transfer ring. Its receipt records 14,218,151,341 serialized tensor bytes and a `KILL_FALSIFIED` overall verdict. Earlier pre-hardening telemetry reached 6.1063 GiB allocated and 6.9629 GiB reserved, with the reservation above the new residency budget. This builder reuses the installed upstream architecture and checkpoint mapping, and reads original cached ranges. It leaves both conversions in place and creates no second copy of their weights. Full-precision teacher weights are unavailable in this cache. The packed native source is what the builder harvests.

### Runtime text tensors

| Component | BF16 bytes | FP32 bytes |
|---|---:|---:|
| Embedding | 926,318,592 | 0 |
| Unpadded head | 921,867,264 | 0 |
| Attention | 1,291,782,144 | 0 |
| Convolution | 1,245,184 | 2,424,832 |
| Routers | 0 | 28,323,840 |
| Loop controllers | 28,311,552 | 56,623,104 |
| Remaining norms and queries | 267,264 | 958,464 |

## Exact byte budgets at B=1 and 512 tokens

The common trunk is **3,258,122,240 bytes** after casting strict-FP32 modules and cropping the head. The resident packed expert set uses original byte layouts. NVFP4 L0–L19 requires `3,981,312 + 497,664 + 8 + 8 = 4,478,992` bytes per expert, including scales, amaxes and two shared denominators repeated in each transferred package. MXFP8 L20–L23 requires `7,962,624 + 248,832 = 8,211,456` bytes per expert. One ID per stored layer costs 122,425,664 bytes. CUDA kernels dequantize one projection at a time to BF16 on Ampere and accumulate expert outputs in FP32.

| Component | Resident slice (16/layer) | Hybrid (16/layer) |
|---|---:|---:|
| Trunk, including embedding and head | 3,258,122,240 | 3,258,122,240 |
| Packed hot experts (384 identities) | 1,958,810,624 | 1,958,810,624 |
| Packed GPU transfer slot | 0 | 8,211,456 |
| BF16 KV upper bound, 48 slots at 512 tokens | 100,663,296 | 100,663,296 |
| FP32 conv-state upper bound, four taps | 5,111,808 | 5,111,808 |
| **Persistent/cache tensor bound** | **5,322,707,968** | **5,330,919,424** |
| Reserve for dequant, attention, CUDA context and allocator | 1,073,741,824 | 1,073,741,824 |
| **Planning envelope** | **6,396,449,792 (5.9572 GiB)** | **6,404,661,248 (5.9648 GiB)** |
| **Requested cap** | **6,979,321,856 (6.5 GiB)** | **6,979,321,856 (6.5 GiB)** |

The two FP32 unpack tables add 1,088 bytes inside the reserve. Including these tables the fixed resident allocation requests total 5,216,933,952 bytes for each slice and 5,225,145,408 bytes for hybrid. BF16 expansion uses 10,616,832 bytes for gate/up or 5,308,416 for down. The 512-token table is a planning calculation. Live sequences were shorter. Allocator rounding, logits, input IDs, CUDA context, intermediate tensors and library workspaces also consume memory. The one-GiB reserve is an engineering allowance. The allocator is limited below the phase cap after external usage and a 128 MiB margin. The builder records peak allocated and reserved bytes and samples device-wide NVML bytes on a nominal 25 ms polling interval. NVML can miss brief intervals. At 512 tokens and identical per-layer quotas, the formulas allow up to 20 resident-only or 20 hybrid experts per layer under the respective planning envelopes. The builder uses a common 16-expert quota for the controlled comparison. The advertised 1M-token context is outside this build. The eight full-attention slots alone would require 34,359,738,368 BF16 KV bytes at 1,048,576 tokens.

**Resident S‑01 and controls** use a fixed quota of 16 IDs at every physical layer. Native top-eight route counts aggregated over all passes on Python calibration texts determine the functional ranking. Ties favor fewer prose calibration hits, then the smaller ID. The random mask samples without replacement using Python seed 353. Magnitude ranks the sum of squared BF16 gate/up and down weights after native unpack, accumulated in FP32. All 3,072 experts were ranked. All masks share the same bytes and 48 applications. Each pruned arm retains native routing and removes cold contributions without rerouting or renormalization. The expert file is closed and the DMA slot released for resident inference. This preserves the teacher coordinate system, although removing contributions changes later hidden states and routes.

**Hybrid** uses the functional mask as a hot cache and preserves all cold contributions. Each miss reads original ranges with `preadv` into one reusable 8,211,456-byte pinned CPU slot. The OS manages the remaining file-backed pages. The expert source totals 15,670,464,672 bytes (14.5943 GiB). Each decode miss transfers 4,478,992 or 8,211,456 bytes, including repeated loop misses. At 44 NVFP4 and four MXFP8 applications the worst case is 1,839,371,776 bytes per token. Prefill shares each unique expert within an application. The JSON counts payload bytes and excludes PCIe overhead and setup. The single slot synchronizes before reuse.

**Parity scope** covers the native checkpoint run by this text-only BF16 implementation. The hot-cache control and all-cold baseline use identical sorted expert order, FP32 weighted accumulation and the same Triton unpacker. Projection comparisons use the installed Transformers converter and expert 0 at each layer. Hot-cache parity tests the effect of placement. It does not certify another serving engine. Prefill uses fixed row shapes for each selected expert, masking inactive rows to keep GEMM shapes independent of suffix routing. The reference PyTorch causal convolution was active. No optimized convolution package was installed.

Source files include the [pipeline plan](../NEW_MODELS_PIPELINE_PLAN.md), [S‑01 kill gates](../../retro_subq_savant15/SUBQ_SAVANT15_RETRO_SWEEP.md), [LPI‑333b ledger](../../../../cartography/PI_IDEAS_LEDGER.md), and [FormA v2 verification receipt]([REDACTED_SECRET:unix_home_path]/hf-releases/staging-siliinkling-2-mini-forma-v2/siliquant_verification_receipt.json).

## Exact ℚ Stage‑1 and the coordinate obstruction

For the dense linear fixture write the teacher as `W = VU` and insert an invertible hidden change of basis `A`, giving `(VA⁻¹)(AU) = W`. For an input subspace `S` with basis matrix `B`, let `P` mask intermediate channels. The paired slice has zero error on `S` exactly when `VA⁻¹(I−P)AUB = 0`. If the decoder is injective on the dropped image, this reduces to `AUS ⊆ im(P)`. In general the decoder may annihilate the dropped image. For a finite data covariance `Σ` whose range is `S`, the squared-output error of `Ŵ` is `tr[(W−Ŵ) Σ (W−Ŵ)ᵀ]`. For a fitted student with fixed harvested features, zero target error requires the target to lie in their span on the relevant support. Values on directions absent during fitting are unidentifiable from that fit.

A routed slice is exact on a task when the sum of omitted weighted expert outputs is zero on that task, assuming retained experts and routing weights are unchanged. Pairwise disjoint output support makes each nonzero selected contribution necessary. A top-k count limits selections per input, while exact fixed-subset coverage depends on the union of routes across inputs and passes. Joint expert/router permutations are functionally invisible. Reusing raw expert IDs in a student with different labels breaks that equivalence. A strict score margin larger than twice the per-score proxy error bounds top-k flips, with a fixed tie policy. The verifier includes a W4 small-margin case where the positive score becomes an exact tie.

Channel scaling moves magnitude between paired factors, and arbitrary hidden mixing changes activation rankings. This fiber freedom leaves the function invariant. A paired permutation preserves the selected subfunction in the teacher gauge. In the fixed student gauge it gives SSE **58**. Rational orthogonal mixing gives SSE **4941/125** even when matching factors are masked together in the teacher gauge. A magnitude slice changes under scaling. The fixture recovers a task-restricted SVD from the observable operator on `S` via exact Gram eigenpairs and verifies zero SSE after alignment. The dominant directions of the unrestricted operator are deliberately off-task. With repeated singular values, only the spectral subspace is intrinsic absent further anchors. Nonlinear softcapped SwiGLU does not admit the full linear basis or scaling symmetry. Inkling‑2 same-checkpoint harvesting preserves paired expert/router labels, and a cross-checkpoint nonlinear transfer needs additional aligned observations.

The exact-rational fixture profiles a dense-plus-top‑1 MoE teacher with its W4 proxy and fits student coefficients by rational least squares using separate training examples. Target MSE is zero for the functional slice. It beats 69 of 70 equal-count random subsets and 35 of 36 subnetworks matched for two dense channels and two experts. The sole tie in each is the functional mask. The magnitude and scrambled slices have positive error. A whole-weight fit also reaches zero target error. The task fixture deliberately limits training support and demonstrates a guarantee there. The archived Qwen LPI‑333b results and the real Inkling held-out research gates are separate evidence. The verifier does not estimate a language-model NLL, a Holm-adjusted p-value or causal specificity on Inkling.

The earlier LPI‑333b Qwen experiment measured W4-to-FP16 support recovery and targeted repair of a quantized model. This run ranks the original mixed-format router directly. A fixed ID can be harvested within this checkpoint because its router and both projections retain the same labels. Even perfect label alignment gives no guarantee about omitted terms. A frequency advantage over the nulls would establish a limited ranking result on this corpus, without establishing lossless substitution or a transferable gauge.

## Reproduction on the local RTX 3080

Run from this directory with a fresh output filename. The CPU audit disables CUDA visibility internally. The last guarded command checks the device after the Python process has exited.

```bash
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 CUDA_VISIBLE_DEVICES=0
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
gpu_python="$HOME/.venvs/aletheia-gpu/bin/python3"
guard_s01() {
  python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$@"
}
guard_s01 "$gpu_python" -I -B build_inkling2_s01_rtx3080.py --dry-run --check-meta
guard_s01 "$gpu_python" -I -B build_inkling2_s01_rtx3080.py --live --corpus s01_corpus.json --output repeat.json
guard_s01 nvidia-smi --query-gpu=name,memory.used,temperature.gpu --format=csv
```

For a separate, untimed parity replay of the archived run use `guard_s01 "$gpu_python" -I -B verify_cached_parity.py replay.json` and repeat the guarded exit check. Run `python3 -I -B -W error verify_live_verdict.py` for the CPU receipt checks.
