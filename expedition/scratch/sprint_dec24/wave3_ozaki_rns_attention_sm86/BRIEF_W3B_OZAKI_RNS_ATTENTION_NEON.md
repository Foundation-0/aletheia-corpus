# Brief: Wave 3B — Orthogonal Silicon Breakthrough (`SOP-28` Tangential Aperture)
# Ozaki FP16-Tensor-Core Split & RNS-CRT Exact Attention (`Q K^T` / `P V`) on Real RTX 3080 (`SM_86`)

You are a Frontier GPU Systems & Numerical Inference Specialist (`Gemini Neon (XHigh)`).
**Mission (`SOP-22b` Braiding × `SOP-28` Tangential Aperture):**
Braid our newly shipped `Moissanite-Labs/kernels#123` (`rns62`/`rns84` exact integer-residue GPU kernels + `glibc244.pdf` coordinate-verified ULP gate, where Katsuhisa Ozaki is a co-author) directly into **real RTX 3080 (`SM_86`) silicon inference** for **ill-conditioned, outlier-spiked long-context attention (`Q K^T` and `P V`)** — testing whether **Ozaki FP16-Tensor-Core Slice GEMM + RNS-CRT (`rns62`) exact accumulation** cures catastrophic outlier cancellation in attention sinks / massive activations while beating FP64 throughput on consumer Ampere (`1/64` FP64 ratio) by `>= 5x`!

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_ozaki_rns_attention_sm86/`
(Create directory if needed.)

## Reference Inputs (Read bounded slices <=120L only!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike4_nsorbit_gpu_devin/nsorbit_certified_kernels_sm8x.py` (our verified `rns62`/`rns84` kernels & NVML harness)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike3_audit_gaps_qwen4/PILLAR_C_T0_REPAIR_RECEIPT.md` (canonical 192-cell `glibc244.pdf` ULP gate — CUDA `exp`/`expm1`/`log1p`/`tanh`/`hypot` exact ULP bounds!)

## MANDATORY HOST GUARD & SILICON HYGIENE (`K-06`, `SOP-13`, `SOP-25`)
1. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True` and `HF_HUB_OFFLINE=1`!
2. Wrap EVERY GPU benchmark execution with:
   `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --require-gpu-idle --min-mem-gib 12 --timeout-seconds 360 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
3. **1-Pass GPU Budget (`profiles/probe.md`):** Design the benchmark cleanly first, syntax-check & unit-test CPU logic first (`CUDA_VISIBLE_DEVICES=""`), then run a SINGLE consolidated GPU benchmark script covering all conditions + matched nulls + negative controls, flushing JSON results BEFORE teardown, verifying `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit!
4. **NVML Telemetry Discipline (`SOP-13`):** Record REAL NVML metrics (`nvml_avg_power_w`, `energy_j_per_tok` / `energy_j_per_op`, `energy_wh_run`, `peak_vram_mib`, `teardown_vram_mib`) and explicitly tag all laptop GPU power/throughput measurements `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (never claim controlled datacentre power).
5. **Zero-Shared-Code R4 Exact Verifier:** Write an independent CPU exact verifier (`verify_ozaki_rns_attention.py`, pure stdlib `int`/`fractions.Fraction` + optional offline receipt check, zero bare `assert`s, `CUDA_VISIBLE_DEVICES=""`) passing `-I -B`, `-I -O -B`, and `-I -B -W error` byte-identically, verifying exact Ozaki slice reconstruction error bounds, RNS-CRT modular reconstruction, softmax ULP budget against `glibc244.pdf` CUDA `exp` (`<= 1.00 ULP`), and killing >= 5 planted numerical/overflow bugs!

## EXPERIMENTAL DESIGN, CONTROLS & KILL GATES (LAWS 2, 3, 5, SOP-25)
Benchmark **5 attention score / output pipelines** on RTX 3080 (`SM_86`, 8 GiB VRAM, careful chunking so peak VRAM `< 4 GiB`!):
1. **Standard BF16 Tensor-Core Attention** (`Q @ K^T` + softmax + `@ V`)
2. **Standard FP16 Tensor-Core Attention**
3. **Standard FP32 Attention** (TF32 disabled via `allow_tf32=False` AND TF32 enabled, recorded separately!)
4. **FP64 Reference Attention** (true Ampere `1/64` FP64 ground truth — plus exact `int`/`Fraction` CPU oracle on small slices `N <= 128`!)
5. **OUR BRAIDED KERNELS:**
   - **(5a) Ozaki FP16-Tensor-Core Split GEMM (`k = 3, 4, 5, 6` mantissa slices via pure FP16 Tensor Cores accumulating into FP32/FP64!)** — true Ozaki scheme on `SM_86` Tensor Cores!
   - **(5b) Hybrid Outlier-Split + `rns62` CRT Exact Accumulation** (exact integer-residue dot products for outlier-spiked channels / near-cancelling heads, paired with `glibc244.pdf`-verified safe CUDA `exp` / max-shifted softmax!)

### Test Regimes (Out-of-Sample Seeds + Matched Nulls + Kill Gates!)
- **Regime 1 — Realistic Heavy-Tailed Attention Sinks / Massive Activations (`d_head = 64, 128`, `seq_len = 512, 1024, 2048, 4096`):**
  Spiked outlier channels (`magnitude 10^3 .. 10^5`, matching documented LLM attention-sink / massive-activation phenomena) superposed on `O(1)` semantic signal + near-cancelling opposite-sign pairs (`cond(Q K^T) = 10^4, 10^7, 10^10`), across multiple independent out-of-sample seeds (`seeds = [101, 202, 303]`).
- **Regime 2 — Matched Well-Conditioned Null (`cond ~ 10`, Gaussian `N(0,1)`):**
  Measure honest overhead when NO outliers/cancellation exist (ZERO cherry-picking — report exact slowdown vs BF16/FP16 on well-conditioned null!).
- **Regime 3 — Long-Context Softmax Normalization & Argmax Rank Preservation (`seq_len = 2048, 4096`):**
  Measure exact **top-1 / top-5 attention-weight rank flip rate**, **KL divergence vs FP64 oracle**, **max absolute & relative error on `Q K^T` and `softmax(Q K^T / sqrt(d)) V`**, AND **wall-clock ms / GFLOP/s / speedup vs FP64**!
- **Negative Controls / Fault Injection (`>= 5` planted bugs):**
  1. Unsplit FP16 overflow (`1e5` outlier -> `Inf`/`NaN` caught!)
  2. Insufficient Ozaki slices (`k = 1` vs `k = 5` on `10^7` cancellation -> failure caught!)
  3. CRT modulus overflow (`rns62` dynamic-range violation -> caught!)
  4. Unshifted softmax overflow (`exp(100)` -> `Inf` caught!)
  5. Scrambled-input matched null (verify rank-flip metrics don't artifactually favor Ozaki on random noise!)

### Strict Kill Gates (Log HONEST PASS / PARTIAL / FALSIFIED!)
- **Kill Gate G1 (Accuracy Recovery):** On `cond = 10^7` outlier-spiked attention where BF16/FP16 fail (`rel_err > 1e-1` or `NaN`/rank-flip `> 20%`) and FP32 loses digits, does Ozaki `k=4..6` or `rns62` achieve **`<= 1e-9` relative error (`0%` top-5 rank flips)** vs FP64?
- **Kill Gate G2 (Consumer Ampere Speedup vs FP64):** On `seq_len = 2048..4096`, does Ozaki FP16-Tensor-Core Split (`k=4..6`) achieve **`>= 5x` wall-clock speedup over FP64** on real RTX 3080 (`SM_86`)?
- **Kill Gate G3 (Honest Crossover `N*` / Overhead Accounting):** Report the EXACT condition-number crossover `kappa*` where Ozaki/RNS-CRT beats FP32/FP16 on accuracy AND the exact throughput ratio vs FP16, TF32, FP32, and FP64 (if Ozaki `k=6` fails G2 on `SM_86` due to slice memory bandwidth, diagnose the exact bottleneck via SOP-25 instead of fudging!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_ozaki_rns_attention_sm86/`)
1. `ozaki_rns_attention_sm86.py` (clean, self-contained, zero `/home/` paths, zero internal IDs, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` NVML telemetry)
2. `RTX3080_OZAKI_RNS_ATTENTION_RECEIPT.json` (full raw numbers across all regimes, seeds, nulls, NVML power/energy, VRAM leak = `0 B`)
3. `verify_ozaki_rns_attention.py` (independent exact CPU verifier, 3-mode R4 parity byte-identical, `>= 5` fault-injection kills)
4. `OZAKI_RNS_ATTENTION_REPORT.md` (crisp British-English scientific report with honest G1/G2/G3 verdicts, crossover `kappa*`, and exact `glibc244.pdf` ULP budget)
5. `FINDINGS.md` (`<= 30L`: exact numbers, verdicts, SHA-256 digests, falsifier results) & `SHA256SUMS.txt` (`sha256sum -c` PASS).

When finished, post a compact `[done]` message (`<= 8` lines, `<= 1,500 B` with `FINDINGS.md` path, SHA-256s, and G1/G2/G3 verdicts) via `post_message` AND call `swarm_wait` in your final turn.
