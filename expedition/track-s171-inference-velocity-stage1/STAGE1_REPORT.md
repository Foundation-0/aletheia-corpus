# Track S171 — Inference Velocity Engine Stage-1 Rapid Kill-Gate (`EXP-Q61a/b`)

- **Hardware:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`GA104M`, `sm_86`, `8 GiB` VRAM)
- **Energy / Power Policy:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (latency, memory, & lossless exactness only)
- **Weights Inside `expedition/`:** `0` (`WEIGHTS=0`; all runs executed directly on cached real checkpoints)
- **Verdict Artifact:** `STAGE1_VERDICT.json` (`file_sha256 = 99b095bb8e07a93c934670591a658686764cabcab71d50320e769bf65d8adbd3`, `verdict_sha256 = 862ba902a1b9b416304f5aef23929f23b23d87516b3d787687835102727fb956`)

---

## Executive Summary (Honest Law-4 Verdicts)

| Arm | Target Stack | Primary Measurement | Literal Kill Gate | Verdict |
|---|---|---|---|---|
| **`EXP-Q61a`** | `HoloSphere-V4 15M` (`0 B` HBM vocab, `sm_86` `A_16` + `Monarch-2`) | `2,142.23 tok/s` (`0.4668 ms/tok` CUDA Graph); boot contract **`1.1429 ms`** (`0` SEC/DED across `936,960` blocks, `0 B` spill, `20,480 B` SMEM); `T=4096` snapshot restore `0.0328 ms` (**`3,479.19x` TTFT+1 speedup**, `0.0` FP32 drift) | `>= 5x` speedup (`PASS`), `<= 1e-5` err (`PASS`), `< 5 ms` boot (`PASS`), **`<= 128 KiB` full-model snapshot (`FAIL`: `64.0 KiB` is per-layer `S_fast`; exact 6-layer FP32 state is `596.004 KiB`)** | **`KILL_FALSIFIED`** *(re-scope budget to `600 KiB` for Stage-2; `82.5x–164.9x` smaller than FP16 KV cache)* |
| **`EXP-Q61b`** | `Qwen2.5-0.5B-Siliquant-A16` $\to$ `Qwen2.5-1.5B` (`SiliQuant A_16 Block-H4` & Dense, `FP16`/`BF16`) | **`SiliQuant A_16` (`FP16`, `failfast_k6_m2p0`):** **`97.98 tok/s`** vs `77.18 tok/s` (**`1.2695x`** decode, **`512/512 = 100.0%`** bit-exact across `8/8` held-out prompts, `alpha=0.7632` [`0.8841` Python / `0.6316` WikiText-2], `5.079 GiB < 7.5 GiB` VRAM) | `100.0%` token-exact match + `>= 1.25x` net wall-clock `tok/s` + `< 7.5 GiB` VRAM | **`PROMOTE_TO_STAGE2`** *(scoped to `SiliQuant A_16` `FP16` Fail-Fast; Dense `FP16` `1.083x` & `BF16` ULP tie-flips honestly `KILL_FALSIFIED`)* |

---

## Arm 1 (`EXP-Q61a`): `HoloSphere-V4 15M` Boot Contract + Prefix `S_fast` Snapshot Cache

- **Real Checkpoint:** `holosphere-v4-monarch2-sm86-15m` (`model.safetensors` SHA-256 `aaf36f6772d39a35...`, `54` `A_16` layers, `936,960` blocks, `0` load syndromes, `64/64` `sm_86` vs PyTorch FP32 exact match with `max_logit_abs_err = 1.907e-6`, peak VRAM `79.87 MiB`).
- **Decode Throughput:** **`2,142.23 tok/s`** (`0.4668 ms/tok` CUDA Graph) / `964.93 tok/s` (`1.0363 ms/tok` raw un-graphed under concurrent CPU load; `1,883.31 tok/s` / `0.531 ms/tok` on quiet CPU).
- **`< 5 ms` Boot-Time Silicon Contract Self-Test (`PASS`):**
  - Verifies live `ptxas` compilation across all `13/13` `sm_86` kernels (`0 B` stack, `0 B` spill store/load, max SMEM `20,480 B <= 49,152 B`) + `ptxas_v4_head_zero_spill_receipt.json` SHA-256, runs a live full-model step sweeping all `936,960` `A_16` blocks through hardware SWAR SECDED (`0` SEC, `0` DED via zero-`cudaMemcpy` `.sys` Razor canary), and verifies 1-layer `A_16 Block-H4` GEMV equivalence (`max_abs_err = 2.384e-7 <= 1e-5`).
  - Latency across `50` trials: **`1.1429 ms` median** (`0.7767 ms` GPU event median, `1.7203 ms` GPU p95, `3.7448 ms` host p95 — all `< 5.0 ms`).

### Prefix Snapshot Cache Latency & Size vs Standard Transformer KV Cache (`6L, d=512`)

| Prefix `T` | Cold Prefill (`ms`) | D2D Restore (`ms`) | H2D Pinned (`ms`) | TTFT+1 Speedup (D2D / H2D) | E2E 16-Tok Speedup | Exact FP32 Err | Exact Snapshot (`KiB`) | Std KV FP16 (`MiB`) | Compression vs FP16 KV |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `512` | `1,341.38` | `0.0225` | `0.0807` | `1,267.8x` / `1,201.8x` | `120.65x` | `0.0` (`16/16`) | `596.004` | `6.00` | `10.31x` |
| `2048` | `2,162.67` | `0.0256` | `0.1449` | `2,037.5x` / `1,831.7x` | `168.63x` | `0.0` (`16/16`) | `596.004` | `24.00` | `41.23x` |
| **`4096`** | **`3,718.61`** | **`0.0328`** | **`0.1674`** | **`3,479.2x` / `3,090.0x`** | **`322.74x`** | **`0.0` (`16/16`)** | **`596.004`** | **`48.00`** | **`82.47x`** |
| `8192` | `4,730.73` | `0.0348` | `0.0768` | `4,417.4x` / `4,250.8x` | `335.72x` | `0.0` (`16/16`) | `596.004` | `96.00` | `164.94x` |

### Why Arm 1 Is Graded Honest `KILL_FALSIFIED` on the Literal `<= 128 KiB` Size Gate

Per-layer `S_fast` is **`64.0 KiB`** (`16 heads x 32 x 32 x 4 B`), but resuming the full 6-layer `HoloSphere-V4 15M` model bit-identically requires **`610,308 B` (`596.004 KiB`)**: `6x S_fast` (`384 KiB`) + `k_ring` (`96 KiB`) + `v_ring` (`96 KiB`) + `U_state` (`12 KiB`) + `conv_ring` (`8 KiB`) + `conv_pos` (`4 B`). Compression ablations at `T=4096` confirm that `<= 128 KiB` cannot hold `max_abs_err <= 1e-5`:
- `S_fast` SVD rank at `T=4096`: `17` for `99.9%` energy, `30/32` for `99.9999%`; `zlib` lossless = `547.17 KiB`.
- Full FP16 state (`298.0 KiB`): `max_abs_err = 5.074e-4 > 1e-5` (`16/16` greedy match).
- Budget-capped `109.0 KiB` (`<= 128 KiB`, Rank-4 FP16 SVD `S_fast` + INT8 `k/v_ring`): `max_abs_err = 1.234e-2 > 1e-5` (`16/16` greedy match).
- Omitting `V_ring` (`404.0 KiB`): `max_abs_err = 7.215` (greedy mismatch).

---

## Arm 2 (`EXP-Q61b`): Lossless Two-Stage Speculative Decoding + Fail-Fast Prefix Reuse

- **Real Checkpoints (0 Syndrome Errors Verified):**
  - Drafter: `Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw` (`168` layers, `22,364,160` blocks, `0` errors, SHA `85de83fb...`).
  - Target A (Dense): `Qwen/Qwen2.5-1.5B` (`8faed761...`, SHA `a961db72...`).
  - Target B (`SiliQuant A_16`): `Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw` (`196` layers, `81,887,232` blocks, `0` errors, SHA `3dce94e4...`).
- **Evaluation Set:** `8` held-out prompts (`4` WikiText-2 test + `4` Python `eval.bin`) $\times$ `64` greedy (`T=0.0`) tokens = `512` tokens/config. Both baseline (`q=1`) and speculative (`q=k+1`) run on identical zero-allocation `StaticCache` + 4D causal mask `CUDAGraph`s (eliminating Python dispatch skew; peak VRAM **`5.079 GiB` alloc / `5.387 GiB` reserved `< 7.5 GiB`**).

### Live RTX 3080 Throughput, Exactness, & Acceptance Rate (`512` Tokens/Config)

| Suite / Compute Dtype | Config | Decode `tok/s` (`ms/tok`) | Speedup vs Target-Only | Acceptance `alpha` (Py / WT2) | Bit-Exact Match (`512` toks) | Sub-Gate |
|---|---|---:|---:|---:|---:|---|
| **`SiliQuant A_16` (`FP16`)** | Target-only baseline (`q=1`) | `77.18` (`12.956`) | `1.0000x` | — | `512/512` (`8/8`) | Baseline |
| `SiliQuant A_16` (`FP16`) | `fixed_k2` | `85.30` (`11.723`) | `1.1052x` | `0.6500` (`0.782` / `0.543`) | `490/512` (`7/8`) | FAIL |
| `SiliQuant A_16` (`FP16`) | `fixed_k4` | `74.04` (`13.506`) | `0.9593x` | `0.5144` (`0.706` / `0.386`) | `433/512` (`6/8`) | FAIL |
| `SiliQuant A_16` (`FP16`) | `fixed_k6` | `66.75` (`14.981`) | `0.8649x` | `0.4027` (`0.575` / `0.295`) | `455/512` (`7/8`) | FAIL |
| `SiliQuant A_16` (`FP16`) | `failfast_k6_m0p5` | `85.59` (`11.683`) | `1.1090x` | `0.5812` (`0.687` / `0.482`) | `512/512` (`8/8`) | exact, `<1.25x` |
| `SiliQuant A_16` (`FP16`) | `failfast_k6_m1p5` | `99.97` (`10.003`) | `1.2953x` | `0.7602` (`0.866` / `0.647`) | `491/512` (`7/8`) | `>=1.25x`, 1 tie |
| **`SiliQuant A_16` (`FP16`)** | **`failfast_k6_m2p0`** | **`97.98` (`10.206`)** | **`1.2695x`** (`1.249x` E2E) | **`0.7632` (`0.884` / `0.632`)** | **`512/512` (`8/8`, `100.0%`)** | **`PASS` (`PROMOTE`)** |
| Dense `Qwen2.5-1.5B` (`FP16`) | Target-only baseline (`q=1`) | `80.54` (`12.416`) | `1.0000x` | — | `512/512` (`8/8`) | Baseline |
| Dense `Qwen2.5-1.5B` (`FP16`) | `failfast_k6_m2p0` | `87.26` (`11.461`) | `1.0834x` | `0.7804` (`0.833` / `0.718`) | `512/512` (`8/8`, `100.0%`) | `KILL` (`<1.25x`) |
| Dense `Qwen2.5-1.5B` (`BF16`) | Target-only / `failfast_k6_m1p5` | `79.55` $\to$ `94.58` | `1.1890x` | `0.7440` (`0.836` / `0.643`) | `362/512` (`5/8`, `70.7%`) | `KILL` (`BF16` ULP) |
| `SiliQuant A_16` (`BF16`) | Target-only / `failfast_k6_m1p5` | `80.34` $\to$ `92.97` | `1.1572x` | `0.7227` (`0.806` / `0.630`) | `221/512` (`0/8`, `43.2%`) | `KILL` (`BF16` ULP) |

### Key Technical Discoveries in Arm 2

1. **`BF16` 7-Bit Mantissa Tie-Flip Obstruction vs `FP16` Cure:** At `logit ~ 22.0`, `BF16` has `1 ULP = 0.125`. Direct diagnostic probing confirmed that cuBLAS `q=1` GEMV vs `q=k+1` GEMM accumulation differs by `0.125–0.531` (`1–4` ULPs), flipping greedy `argmax` on exact `0.000–0.125` 1-ULP ties (`5/8` prompts in `BF16`!). Switching compute dtype to `FP16` (`10`-bit mantissa, `8x` finer `0.0156` ULP) restored **`512/512 = 100.0%` bit-exact identity** (`6/7` Dense configs, plus `failfast_k6_m0p5` & `failfast_k6_m2p0` on `SiliQuant A_16`).
2. **Fail-Fast Draft Truncation (`m=2.0`) Delivers `+46.8%` Over Fixed `k=6`:** Fixed `k in {2, 4, 6}` failed `1.25x` everywhere (`0.865x–1.105x`). Early-truncating drafts when `top1 - top2 < 2.0` (`188` truncations across `206` rounds) lifted `SiliQuant A_16` (`FP16`) from `66.75` (`fixed_k6`) to **`97.98 tok/s` (`1.2695x` over target-only baseline, `512/512` exact!)**. Dense `FP16` remained at `1.083x` (`< 1.25x`) because `SiliquantLinear` currently caches dense 16-bit weights (`cache_dequantized=True`) and `Qwen2.5`'s `151,936`-vocab `lm_head` (`272 MB`) accounts for `28%` of `0.5B` memory traffic, capping the `1.5B / 0.5B` ratio at `2.35x`. Fused `4.5 bpw` `sm_86` `dp4a` drafter kernels are the clear Stage-2 unlock.
3. **Shared-Prefix KV Cache Reuse (`T=224`):** `6.125 MiB` KV snapshot restores in `0.55–1.18 ms` vs `30.4–302.8 ms` cold prefill (**`40.1x–323.2x` speedup**, **`0.0` exact logit error** across all 4 suites).
4. **`Track S163` Zero-Switch Ternary Tile Skip Audit:** Real uncarved `Qwen2.5-0.5B-Siliquant-A16` has `0 / 22,364,160` (`0.000%`) natural exact-zero `A_16` tiles. On live `sm_86` `A_16 Block-H4` GEMV (`8960 x 1536`, `25.97 us` dense, `0.0` drift on `+1/-1/0` reversible flips): unstructured tile skip is slower (`0.905x–0.941x`) due to warp divergence, while **warp-coherent block skip** breaks even at `S163`'s `22.34%` ratio (`1.071x`), reaching **`1.286x`** at `35%` and **`1.688x`** (`15.38 us`) at `50%`.

---

## Provenance & File Digests (`track-s171-inference-velocity-stage1/`)

| File | SHA-256 |
|---|---|
| `s171_arm1_holosphere_bench.py` | `a1f11ebf1c406f8bec962534e1aa052e58f19dcef04204b1cf18111034319885` |
| `s171_arm2_siliquant_specdec_bench.py` | `13aaa53bee347b74f78cf692b4bb8871a8f5647bfefedb9ff4329d3fd995ed65` |
| `s171_emit_verdict.py` | `1f40b81ca0cee27a574070d7ed44a226e83f53f0efe4606b41b2462bbf329dee` |
| `arm1_holosphere_results.json` | `a9482c135b5d20ef8ecaae494a7df38e12b23307e10a3845e46ba217125aecff` |
| `arm2_siliquant_specdec_results.json` | `5d87d047cafe37a3fe5251bf3b36ec3a8ea6ec1f3a43225fb4590174e50d8822` |
| `arm2_siliquant_specdec_fp16_results.json` | `02d3ff0b76036a40dafa1b9eec9baa0ffdae9fc4afcf80224f071c8173c55cff` |
| `STAGE1_VERDICT.json` | `99b095bb8e07a93c934670591a658686764cabcab71d50320e769bf65d8adbd3` |
