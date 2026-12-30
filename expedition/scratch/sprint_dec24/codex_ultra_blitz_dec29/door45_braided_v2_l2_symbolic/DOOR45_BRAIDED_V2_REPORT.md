# Door 45 | Cached decode at scale and learned symbolic routing

**29 December 2026 · CPU evaluation and offline SM_86 compilation · live gates unmeasured**

The mixed observer retained **3,456/3,456** signed 2T products on CPU, with zero positive drift on each byte seed. The learned routing system and typed executor answered **280/280** held-out graph queries, compared with **184/280** for the innovation policy. There was one false trigger in 560 negatives and no crossed hits. A live 6/6 result requires the separate hardware run below.

## One command for the assigned RTX 3080 slot

Assume the assigned physical GPU is index 0. Use this command once in the live shell.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door45_braided_v2_l2_symbolic && printf '%s  PREREG_SHA256SUMS\n' 0370ced646361102aac243884b6dfc7b252315f372b8093bd53012058a7b1cea | sha256sum -c - && CUDA_VISIBLE_DEVICES=0 ./launch45.sh
```

[launch45.sh](launch45.sh) validates the manifests and runs [run_door45_gpu_bench.py](run_door45_gpu_bench.py) with `--device cuda` under a 300 s outer timeout. The runner checks the 8 GiB RTX 3080 Laptop GPU, SM_86, UUID and software versions. It reserves `gpu/STAGE1_VERDICT.json` exclusively. Preserve it and stderr, including on timeout. Exit 0 means complete PASS, exit 1 complete KILL when accompanied by that verdict, exit 2 invalid execution and 124 or a kill signal timeout. An absent, incomplete or invalid result cannot pass. The worker used empty CUDA visibility. The guard rejects a hidden device before starting Python.

The 84 windows require at least 176.4 seconds including same-arm warmups. The remaining 103.6 seconds to the KG-6 threshold cover imports, model evaluation, JIT, setup, capture, overshoot, memory cleanup and audit. Only the assigned run can establish time, peak VRAM, launch safety, throughput, energy and crossover. The process checks **6 GiB** host RSS in CUDA mode and **2 GiB** in CPU mode, caps allocator reservation at 2.5 GiB or less and requires sampled whole-board use below 4 GiB. It clears cuBLAS workspaces, empties the allocator cache and demands zero live allocated bytes. Sampling cannot rule out spikes between polls.

Replay any completed GPU verdict from this directory with CUDA hidden.

```bash
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B audit45.py gpu/STAGE1_VERDICT.json
```

## What the live run tests

The [preregistration](PREREG_DOOR45.md) fixes the 14 paired cells, software, model construction, decisions, guards and measurement protocol. [verdict45.py](verdict45.py) reconstructs each decision. Dense Kalman is keyed by `Kalman_CSp1_FP32_CUDAGraph` because its observer stays FP32. It is the prompt's FP16 dense-FFN comparator.

| Gate | Registered test | CPU or offline evidence |
| --- | --- | --- |
| KG-1 | ≥2× tok/s over RoPE at every L=2048, ≥1.25× over dense Kalman and >1× over RoPE at d≥2048 | Live only |
| KG-2 | All six signed-word cells perfect, crossed controls at chance, drift ≤0.001, mixed penalty ≤0.015 bpb at 1024 and destructive transport control | CPU thresholds met |
| KG-3 | Same cells in gross NVML tok/J, ≥2× joint and ≥1.20× incremental | Live only |
| KG-4 | Each length ≥95% exact and ≥25 pp over innovation, each negative and swap rate <5% | CPU thresholds met |
| KG-5 | Strictly increasing geometric mean incremental speedup across widths, a measured win and positive fitted slope | Live only |
| KG-6 | ≤280 s, memory and cleanup limits, replay plus 18 mutation rejections | CPU audit only |

The receipt stores the aggregate rates in `effects.rates`, paired and pooled ratios in `effects.speedups`, the width fit in `effects.crossover`, and per-cell cache sizes, parity probes, peak allocations and energy windows in `decode`. `resources.raw_s_w_bytes` contains the complete NVML sample series. The run invokes the replay and mutation code before publishing a result. An audit PASS means the receipt is internally consistent. A scientifically negative verdict can pass the audit.

## What changed from Door 40

I verified both historical manifests against the local files and their recorded digests. [Historical extract](verification/history.json) records the hashes and comparisons. The [Door 40 receipt](../door40_braided_nextgen_arch/gpu/STAGE1_VERDICT.json) starts with SHA-256 `2362e84a`. It used the amended host cap and finished in 183.40 s. The local [Door 30 implementation](../door30_door26b_kalman_so3_triton/) supplies the observer and corpus. Door 40's actual direct Zorn kernel is in [triton_z21_block_gemm.py](../door40_braided_nextgen_arch/triton_z21_block_gemm.py).

The prior primary byte model had hidden width **64** and a **256**-way output. Its separate wide experiment inserted two 4096-square maps. At L=2048, the dense observer beat RoPE by 1.6341× in cached tok/s. Its mixed version retained 0.4704× of that observer rate, or 0.7687× of RoPE. A separate 4096-square depth-eight kernel test reached 1.5857× at m=1. Those timings used different workloads. The 0.6067× training comparison retired rank BMM from all Door 45 training. Only the direct product is used for packed inference.

**Scope of the evidence.** The learned byte, signed-word and symbolic tests use independently trained width-64 checkpoints. They preserve the original free matrices through the scalar-lift converter before LUT4 rounding. The scale study uses seeded native tied Zorn blocks in complete, untrained wide decoders. Shared mechanics do not transfer the learned quality scores to these wide models. A successful run would establish the six registered properties across these workloads. Quality of a trained wide model and end-to-end performance including parsing or prefill remain open.

## Width, working set and the crossover

[decode45.py](decode45.py) constructs independent layers at each depth, a d-way input and output vocabulary, RMS normalization, a residual mixer, width-3d SwiGLU and a residual down projection. The RoPE arm runs FP16 multi-head attention with full-width QKV and 64 channels per head. [mixers45.py](mixers45.py) fuses rotated Q and K with KV append. The two Kalman arms share an FP32 rank-d/16 factorization for the input and post-observer maps. This choice leaves room for paired models and their caches. Both keep d/4 independent quaternion heads, FP32 unit transport, scalar Riccati covariance and the FP32 adjoint. Mixer parameter counts differ from RoPE. The incremental comparison holds the entire mixer fixed.

Each graph captures eight dependent m=1 steps after real prefill. Each consumes the previous device argmax, looks up the embedding, advances all layers and produces logits and the next ID. Replays restart at the same immutable prefix. The RoPE tail is overwritten before it is read. Kalman starts from the final posterior of each layer. The graph contains no Python calls between tokens. Warmup, replay launch and timing occur on a non-default stream. Packed and dense logits are also compared on identical forced tokens to separate numerical errors from greedy divergence.

[The packed kernel](zorn45.py) loads a contiguous int32 per octet, takes eight low-to-high nibbles through a register table using warp shuffles, and uses the 32-product left action. Each CTA computes eight outputs with one to four warps. The up kernel evaluates both gate and value, rounding the projections to half, then applies SiLU and multiplies. Down adds the residual before writing. The readout uses the same product with a plain store. The controls read the exact FP16 expansion. Four bits save **8×** relative to a 32-bit coefficient and **4×** relative to a 16-bit coefficient. The additional eightfold tying gives 32× fewer code bytes than the expanded FP16 matrix, plus 32 bytes per LUT. These are storage ratios.

Calculated tensor sizes below use binary units. FFN totals include the readout. Shared residence counts all model weights together, including the dense prefill copy, both mixers and the embedding. Cache columns include L=2048 plus eight tail slots where applicable. These figures exclude workspaces and allocator overhead.

| d | Layers | FP16 up/gate MiB | Dense FFN total MiB | Packed FFN total MiB | All weights MiB | RoPE cache MiB | Kalman cache KiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 4 | 0.75 | 4.625 | 0.145 | 7.32 | 8.53 | 5 |
| 1024 | 4 | 12 | 74 | 2.313 | 117.06 | 32.63 | 20 |
| 2048 | 4 | 48 | 296 | 9.250 | 468.25 | 64.75 | 40 |
| 4096 | 4 | 192 | 1,184 | 37.000 | 1,873.00 | 129.00 | 80 |
| 2048 | 8 | 48 | 584 | 18.251 | 920.25 | 129.00 | 80 |
| 2048 | 12 | 48 | 872 | 27.251 | 1,372.25 | 193.25 | 120 |

For depth h, the expanded FFN and readout take \(2(9h+1)d^2\) bytes. Their packed representation uses \((9h+1)d^2/16 + 32(2h+1)\) bytes. RoPE cache costs \((4hd+256)(L+8)\) bytes with the shared angle table. Kalman keeps \(5hd\) bytes. For a warm map with B weight bytes and C available L2 bytes, the working hypothesis is

\[
T \approx t_{\rm launch}+\max\left(\frac{F}{P},\frac{\min(B,C)}{BW_{L2}}+
\frac{(B-C)_+}{BW_{\rm DRAM}}\right).
\]

Here F is operation count, P is effective arithmetic throughput, and the bandwidths are effective rates. At a nominal 4 MiB the FP16 up/gate, down and square readout reach capacity at d ≈ **591, 836 and 1,448** respectively. Even at d=256, four FFNs plus readout already exceed 4 MiB together. Individual matrices fitting does not guarantee reuse. Launch cost, arithmetic, occupancy and cache traffic all affect the measured speed.

**Empirical d\*** is a wall-time break-even estimate. Use four-layer throughput ratios, take the geometric mean over lengths, bracket unity with sampled widths and interpolate in log coordinates. Report only a bound when the crossing falls outside the grid. Separately regress mean microseconds saved per token against excess largest-matrix MiB using measured capacity. Report the slope, intercept, R² and fitted crossing when defined. Four widths cannot identify an exact continuous threshold or establish that L2 caused a speed change.

NVML counts need particular care. The Door 40 trace contains 6,947 samples and only 352 adjacent changes in reported watts. Door 45 requires ≥50 polls per window and records changes too. The two opposite-order windows charge host launch and synchronization time and integrate gross board power by trapezoids. Poll counts are not independent sensor updates. Residual smoothing, clocks and temperature can still influence ratios.

## Learned quality on CPU

[Quality evaluation](quality45.py) loads frozen FP32 parameters from six independent fits and applies the mixed placement after training. The signed readout retains opposite lifts of the binary tetrahedral group. Carrying only the sign-invariant adjoint would identify those lifts. The sequential [C reference](word_ref45.c) uses features of individual letters and receives no product table. Its largest terminal logit difference on the PyTorch tree probes was 1.27 × 10⁻⁵ or less.

| Word seed | FP32 hits at 256 / 1024 | Mixed hits at 256 / 1024 | Transport-only LUT4 hits at 256 / 1024 |
| ---: | ---: | ---: | ---: |
| 811 | 576 / 576 | 576 / 576 | 519 / 165 |
| 823 | 576 / 576 | 576 / 576 | 561 / 363 |
| 827 | 576 / 576 | 576 / 576 | 560 / 320 |

Each entry is out of 576. Dense and mixed each scored 24/576 in every crossed cell. The transport-only control lost 411, 213 and 256 hits at 1024. Door 40's 416 lost hits were for its all-quantized arm on seed 811.

| Byte seed | FP32 bpb at 1024 | Mixed bpb at 1024 | Mixed penalty | Positive drift for both |
| ---: | ---: | ---: | ---: | ---: |
| 2303 | 2.943576 | 2.952847 | +0.009271 | 0.0000 |
| 2311 | 2.927865 | 2.936510 | +0.008645 | 0.0000 |
| 2333 | 2.937769 | 2.946494 | +0.008725 | 0.0000 |

The 128, 512 and 1024 reset grids use the same 61,440 held-out WikiText-2 validation targets per checkpoint. Positive drift means max(0, bpb at 1024 minus bpb at 128). A zero value allows the longer context to improve. The largest mixed penalty was 0.009272 bpb or less. [Training receipts](quality_assets/training.json) include the data split checks, optimizer histories and hashes.

## Symbolic selection and exact execution on CPU

[Graph training](graph_train45.py) fits matched neural-only controls and freezes the mixed observer. The [2,149-parameter head](graph_router45.py) shares a 128→16→5 network between intent and pointer slots. Intent sees one opener embedding and the final top-layer mean. The modifier is available only through that mean. Four permuted argument tags receive learned role predictions, which copy the corresponding original bytes. The verifier requires posterior variance and normalized innovation within their independently calibrated three-standard-deviation intervals. Each positive, syntax edit and prose control receives its own online decision.

Training uses 192-byte programs. Evaluation changes generator seeds, opaque identifiers, prose and lengths. The seven task families include reachability, distance, cycles, parity, order, carry and binding. Each sibling pair has identical byte histograms and the same final three quarters, but different answers. Swapping predictions tests dependence on early information. The [executor](graph45.py) recomputes the answer from public records and extracted fields, independently of the [oracle](graph_cases45.py). Argument extraction was correct on all 280 requests.

| L | RoPE only | Kalman only | Innovation | Learned + executor | Gain | Swapped | False syntax / prose |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 22 | 22 | 48 | 70 | +31.43 pp | 0 | 0 / 0 |
| 1024 | 22 | 22 | 48 | 70 | +31.43 pp | 0 | 0 / 0 |
| 2048 | 22 | 22 | 43 | 70 | +38.57 pp | 0 | 0 / 0 |
| 4096 | 22 | 22 | 45 | 70 | +35.71 pp | 0 | 0 / 1 |

Each count is out of 70. Mixed without execution also scored 22 per length. The innovation policy had perfect argument extraction when selected. It called on 136 positives and 289 negatives. The candidate called on 280 positives and one negative. This compares online policies with different call counts. In hindsight, neither polarity of a single innovation cutoff could select even one positive while keeping both negative rates below 5% at the same length.

Removing the mean from the head raised syntax false triggers from 0 to 140/280. The verifier vetoed no actual decisions. Injected posterior and innovation outliers were rejected, so the check operates, but these data show no added accuracy from that veto. The trained head learned a fixed command grammar and the executor supplies exact answers. General natural-language extraction, zero leakage beyond these controls, and the cost of invoking a coprocessor in a wide deployment remain untested. [GRAPH_PROTOCOL.md](GRAPH_PROTOCOL.md) details the initial failed calibration pilot, fresh final splits and the complete wire format.

## Reproduction and evidence

The [preregistration manifest](PREREG_SHA256SUMS) covers 50 inputs, including the two mode-specific RSS caps, verification scripts, data, trained parameters and both protocols. Its digest is `0370ced646361102aac243884b6dfc7b252315f372b8093bd53012058a7b1cea`. [SHA256SUMS](SHA256SUMS) additionally covers the report and CPU evidence. The live receipt and ongoing worker log are deliberately outside both manifests. The relative `data` symlink requires the adjacent Door 30 parquet files. The CPU reference needs a C compiler. All verification used Python 3.12.16, Torch 2.15.0+cu132 and Triton 3.9.0.

Run the serial CPU protocol from this directory with `./verify.sh`. For only the full smoke and its independent audit, run the following.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset TRITON_INTERPRET TRITON_FORCE_DISABLE_FP_FUSION
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B run_door45_gpu_bench.py --device cpu --smoke
"$py" -I -B audit45.py
```

[CPU smoke](verification/CPU_SMOKE.json) contains per-example predictions, losses, saved means, trigger scores, arguments and generated IDs. Its file SHA-256 is `3779b3648f71427d2ca7e7fbd8a5195280f7f7d6f7bc72a99651241b5e94b3bd`. All three d=256 contexts had the same eight greedy IDs on packed and expanded Kalman. The largest matched-input relative logit error was 0.000603. At L=256, append versus fresh prefill gave zero relative error for RoPE and dense Kalman and 0.000394 for packed Kalman. The [audit](verification/audit.json) rejected 18/18 mutations covering the seal, grid, cache, numerical probes, predictions, routing, energy, resource limits and decisions. Synthetic traces exercised energy, boundary and crossover arithmetic only. No CPU run produced hardware rates.

To reproduce the checkpoint training separately, use a fresh directory for both outputs and compare it to the frozen files. The wrapper never retrains in a live slot.

```bash
out="$(mktemp -d)"
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B train_quality45.py "$out/quality"
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B graph_train45.py "$out/graph"
diff -r quality_assets "$out/quality"
diff -r graph_assets "$out/graph"
```

### Offline compiler and parity checks

The compiler was given `GPUTarget('cuda', 86, 32)` with runtime driver activation blocked. The three compile receipts cover 84 specializations, including the packed expansion paths and inherited regression variants. None reported register spills or a stack frame. Compiler resources are per-specialization maxima within each group. They do not establish device timing or successful graph capture.

| Compile receipt | Specializations | Max registers per thread | Max shared bytes |
| --- | ---: | ---: | ---: |
| [Inherited observer and lifted projections](verification/observer_sm86.json) | 44 | 83 | 1,024 |
| [Scaled observer and rotary append](verification/mixers_sm86.json) | 20 | 56 | 0 |
| [Native packed decode and expansion](verification/zorn_sm86.json) | 20 | 51 | 128 |

[Inherited interpreter checks](verification/observer_interpreter.json) matched all six rounded projection references exactly and gave a maximum scan discrepancy of 9.54 × 10⁻⁷. The [scaled mixers](verification/mixers_interpreter.json) matched all 12 rotary fixtures exactly. The largest observed quaternion and state error was 1.32 × 10⁻⁶ or less.

[Native packed parity](verification/zorn_interpreter.json) verified all 475,136 expansion fixture coefficients exactly. Across the full input widths and 288 probed output coordinates, the literal Triton interpreter differed from the rounded reference by at most 1.20 × 10⁻⁷. The independent CPU direct product covered all 59,392 linear outputs in the 12 shape tests with maximum relative L2 error 0.000219 against FP64.

**R4 passed 3/3 across all eight stages.** [R4.json](verification/R4.json) records the byte hashes from isolated Python, optimized Python and warnings-as-errors Python. The [run log](verification/R4.log) records 24 successful stage invocations and a maximum child RSS of 1,128,364 KiB. All device gates in the CPU receipt remain `UNMEASURED_CPU`.
