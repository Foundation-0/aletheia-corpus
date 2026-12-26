# Clean-Room `sm_86` 1-Pass Graphed W4A16 GEMV + `<50 µs` Self-Speculative Loop/Suffix Draft Engine for Dory 2.0 4B (`LPI-339b`)

**License / Clean-Room Status:** 100% Apache-2.0 clean-room C11 / CUDA C++ / Python written from first principles (`0` Neutrino code/binaries, `0` Claude calls, `0` bare `assert`s, `0` host-path literals, `0` `__pycache__`).
**Hardware Verified:** Local NVIDIA GeForce RTX 3080 Laptop GPU (`sm_86`, 8 GiB VRAM, `384 GB/s` theoretical GDDR6 peak) strictly serialized via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 180` (`end_memory_allocated_bytes == 0`), plus 3-mode CPU R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) and native `ASan + UBSan -fno-sanitize-recover=all`.

---

## 1. Exact Dory 2.0 4B Matrix Dimensions (Verified from Real Safetensors Headers)

Parsed directly from `dory2_raw/header_model-00001-of-00002.safetensors.json` and `header_model-00002-of-00002.safetensors.json` via `dory2_shapes.py`:
- **Total tensors:** `774` BF16 tensors (`52` unique layers: `I = 14` [`6` GDP, `6` MLP, `2` ATTN], `R = 24` [`11` GDP, `10` MLP, `3` ATTN], `O = 14` [`6` GDP, `7` MLP, `1` ATTN]).
- **Effective decode depth:** `D_eff(k) = 28 + 24k` -> **`52` layers at `k=1`** (`309` unfused GEMVs), **`124` layers at `k=4`** (`783` unfused GEMVs -> **`473` fused GEMVs** after drop-in concatenation of `gdp.fused_in_proj = (14720, 3072)` and `attn.fused_qkv_proj = (5120, 3072)`).
- **Exact `k=4` W4A16 group-128 weight traffic per token:** `3.945 GB` symmetric body (`4.152 GB` incl. W4 `lm_head`; `4.278 GB` asymmetric). Every `K in {256, 3072, 12288}` divides `128`; every `N` divides `32`.

---

## 2. Engine 1: Clean-Room `sm_86` 1-Pass CUDA-Graphed W4A16 GEMV (`M = 1..8`) + `G6` Split-K (`M >= 16`)

**Implementation:** `dory2_w4a16_gemv_sm86.cu` (`libdory2_w4a16_sm86.so`, `nvcc -O3 -arch=sm_86 -Xptxas -v`), wrapped via zero-ABI-coupling `ctypes` (`dory2_w4a16.py`), compared head-to-head against our clean-room Triton baseline (`dory2_w4a16_triton.py`) and PyTorch FP16 `cuBLAS` (`F.linear`).

### 2.1 Compilation & PTXAS Zero-Spill Audit
- **58 / 58 compiled `sm_86` kernel entry points:** **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`**, `0` warnings, `0` errors (`ptxas_sm86.log`).
- `w4a16_gemv_1pass_direct_kernel<half, BM=1>`: **`38` registers, `0` barriers, `0 B` smem** (max `sm_86` warp occupancy).
- `w4a16_g6_splitk_wmma_stage1_kernel` (native `sm_86` FP16/BF16 `WMMA 16×16×16` -> FP32): **`40` registers, `21,760 B` smem** (`4` blocks/SM).
- **Operators supported:** symmetric (`z=8`) & asymmetric (`per-group FP16/BF16 zero`) group-128 INT4 (`uint32` 8 nibbles), FP16 & BF16 I/O, zero-`I2F` FP16 magic-bias `0x6400` unpack, optional fused 7-stage in-warp `H_128 / sqrt(128)` FWHT + diagonal signs + **`KG-335G-5` 128-bit Walsh coset mask**, 1-pass small-`N` cooperative block (`N <= 512`), 1-pass `WMMA` (`M=3..8`, `split_k=1`, `0` workspace), and deterministic 2-stage `G6` Split-K `WMMA` (`M >= 9`, static caller workspace, `0` atomicAdd, 100% CUDA-Graph capture-safe).

### 2.2 Live `sm_86` Numerical Parity & Coset Isolation (`GPU_SM86_BENCH.json`)
- **22 / 22 parity cases PASSED** (spanning `M in {1, 2, 4, 8, 16, 32, 64, 128}`, FP16 & BF16, symmetric & asymmetric, small-`N` `96/256/288/512`, small-`K` `256`, large-`K` `12288`, fused `H_128` Hadamard + signs, and `G6` Split-K) + `lm_head` `16384×3072` slice:
  - Worst FP16 `max_abs_err`: **`0.000977`** (`< 1e-2` gate by `10.2×`; `lm_head` slice `0.000244`).
  - Worst BF16 `max_abs_err`: **`0.007812`** (`< 1e-2` gate).
  - Live `sm_86` GPU **`KG-335G-5` `96/32` orthogonal Walsh coset crosstalk**: **`0.000000`**.
  - Eager vs CUDA-Graph output diff across all `472` fused and `782` unfused ops: **`0.0`** (bit-identical).
  - Post-run GPU memory teardown: `end_memory_allocated_bytes = 0`.

### 2.3 Live RTX 3080 Laptop (`sm_86`) Per-Shape `M = 1` Bandwidth & Speedup (`384 GB/s` Peak Ref)

| Dory 2.0 4B Shape | `N × K` | `sm_86` CUDA (`µs`) | Achieved `GB/s` (`%` Peak) | Triton Baseline (`µs` / Speedup) | PyTorch FP16 `cuBLAS` (`µs` / Speedup) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`lm_head` (W4)** | `131072 × 3072` | **`563.06`** | **`369.2` (`96.1%`)** | `1324.08` (**`2.35×`**) | — *(W4-only bench)* |
| **`gdp.fused_in_proj`** | `14720 × 3072` | **`66.21`** | **`352.7` (`91.8%`)** | `115.02` (**`1.74×`**) | `259.69` (**`3.92×`**) |
| **`gdp.v_proj`** | `9216 × 3072` | **`42.68`** | **`342.6` (`89.2%`)** | `72.91` (**`1.71×`**) | `168.12` (**`3.94×`**) |
| **`mlp.up_proj`** | `12288 × 3072` | **`58.01`** | **`336.1` (`87.5%`)** | `123.88` (**`2.14×`**) | `240.01` (**`4.14×`**) |
| **`mlp.down_proj`** | `3072 × 12288` | **`58.09`** | **`335.6` (`87.4%`)** | `107.37` (**`1.85×`**) | `210.53` (**`3.62×`**) |
| **`attn.fused_qkv_proj`** | `5120 × 3072` | **`25.82`** | **`314.7` (`82.0%`)** | `50.38` (**`1.95×`**) | `92.84` (**`3.60×`**) |
| **`gdp.out/z`, `attn.q/o`, `su`** | `3072 × 3072` | **`15.63`** | **`312.1` (`81.3%`)** | `28.90` (**`1.85×`**) | `57.60` (**`3.68×`**) |
| `gdp.k_proj` | `1536 × 3072` | `10.63` | `229.8` (`59.8%`) | `19.69` (`1.85×`) | `33.02` (`3.11×`) |
| `attn.k_proj / v_proj` | `1024 × 3072` | `10.09` | `161.6` (`42.1%`) | `19.40` (`1.92×`) | `20.60` (`2.04×`) |
| `gdp.q / b / a`, `lc.down / up` | `96..512 × 3072`, `3072 × 256` | `10.24–10.70` | `14.8–79.9` *(launch floor)* | `15.31–19.33` (`1.48–1.89×`) | `9.54–10.54` (`0.91–1.02×`) |

### 2.4 Projected Full 124-Layer `k = 4` Body Latency Across `M = 1..32` & Real CUDA-Graph Replay

| Batch `M` (Role) | `sm_86` CUDA Fused `472` ops (`ms`) | `sm_86` CUDA Unfused `782` ops (`ms`) | Triton Fused `472` ops (`ms`) | FP16 `cuBLAS` Fused `472` ops (`ms`) | CUDA Fused Speedup (`vs Triton` / `vs FP16`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`M = 1`** (`B=1` AR decode) | **`13.714`** (`14.277` + `lm_head`) | `15.775` | `25.154` | `46.343` | **`1.83×`** / **`3.38×`** |
| **`M = 4`** (`k=1/2->4` verify) | **`31.225`** (`32.239` + `lm_head`) | `34.702` | `90.586` | `48.646` | **`2.90×`** / **`1.56×`** |
| **`M = 8`** (`8`-tok tree verify) | **`35.267`** (`36.300` + `lm_head`) | `39.352` | `197.435` | `49.113` | **`5.60×`** / **`1.39×`** |
| **`M = 16`** (`G6` Split-K verify) | **`27.719`** (`1.73 ms/tok`!) | `28.144` | `39.613` | `49.231` | **`1.43×`** / **`1.78×`** |
| **`M = 32`** (`G6` Split-K prefill) | **`44.204`** (`1.38 ms/tok`!) | `45.026` | `59.004` | `51.870` | **`1.33×`** / **`1.17×`** |

- **Real 124-Layer `k = 4` CUDA-Graph Capture & Replay (`M = 1`, peak `82.17 MiB` VRAM, `0.0` diff vs eager):**
  - Fused `472` ops: **`13.978 ms`** graph wall-clock (`14.157 ms` lean C-ABI eager; saves `0.179 ms/tok`).
  - Unfused `782` ops: **`14.544 ms`** graph wall-clock (`15.041 ms` lean C-ABI eager; saves `0.497 ms/tok`).
  - **Key Roofline Insights:** (a) Fusing `gdp.in_proj` and `attn.qkv_proj` eliminates `310` small-`N` kernel launches per `k=4` token, cutting linear time **`-2.06 ms/tok`** (`15.78 -> 13.71 ms`). (b) On `lm_head (131072×3072)`, `M=4` (`1014 µs`) and `M=8` (`1033 µs`) beat Triton by **`5.61×`** and **`10.95×`**. (c) `M=16` (`27.72 ms`) beats `M=8` (`35.27 ms`) because `M=16` enables `G6` `split_k = 2..8` on small-`N` shapes while `M=8` defaults to strictly 1-pass `split_k = 1` (0 workspace); callers with a static workspace can pass `split_k > 1` at `M=4..8` too.
  - **Honest Law-4 Scope Disclosure:** These numbers measure the `sm_86` W4A16 linear projections + CUDA-Graph dispatch (`< 85 MiB` body pool), NOT full end-to-end Dory 2.0 inference including GDP causal conv1d, Householder state updates, NoPE GQA attention, RMSNorm, and `relu²` activations.

---

## 3. Engine 2: `<50 µs` SuffixAutomaton + `Daughter A4` + `k=1/2->4` Loop-Draft + `KG-335G-1` + `TWCR-v1`

**Implementation:** `suffix_draft.c` (`libsuffix_draft.so`, `24 KB`, `-O3 -march=native -Wall -Wextra -Werror`) + `dory2_fast_draft.py` (zero external dependencies). Verified with native `ASan + UBSan -fno-sanitize-recover=all` (`0` errors, `0` leaks) and 3-mode CPU R4 (`-I -B`, `-I -O -B`, `-I -B -W error` -> **`cmp` byte-identical `CPU_R4_RESULTS.json`**).

### 3.1 Real Multi-KB CPU Latency (`10,000` Warmed Code/Math Tokens, Vocab `0..131,071`, `CPU_LATENCY_BENCH.json`)

| Operation (`ptr_dim=64, ptr_window=128, draft_k=4, shortlist_k=8`) | Mean (`µs`) | `p50` (`µs`) | **`p95` (`µs`)** | `p99` (`µs`) | Max (`µs`) | Kill Gate (`p95 < 50 µs`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `append_only` (`O(1)` SAM + `A4` HalfShift-K ring) | `0.741` | `0.725` | **`0.813`** | `0.941` | `6.443` | **PASS (`61.5×` headroom)** |
| **`step_raw_fast`** (zero-alloc append + SAM + `A4` + Tier-1) | **`9.053`** | **`9.165`** | **`10.077`** | **`10.428`** | `22.821` | **PASS (`4.96×` headroom)** |
| `step_full_python` (full Python `DraftProposal` object) | `12.163` | `12.233` | **`13.253`** | `13.991` | `30.260` | **PASS (`3.77×` headroom)** |

### 3.2 Exact Algorithmic & Lossless Verification (`CPU_R4_RESULTS.json`, 3× `-I` Bit-Identical)

| Verification Gate | Exact Measured Result | Status |
| :--- | :--- | :---: |
| **Exact SAM vs Brute-Force + PurePython Oracle** (`372` mixed + `512` ASan toks) | `0` C mismatches, `0` PurePython mismatches (`100%` exact endpos) | **PASS** |
| **`Daughter A4` (`PostBlock-Shift-Ptr` + `LogPower-Pos`)** | Resolves 2-hop ambiguous recency `(10,20)->40` #1 AND skip-bigram `999` #1 when SAM `match_len == 0` | **PASS** |
| **`KG-335G-1` 1-Bit Waiting & Beating Identity** | `1,681 / 1,681` exact on `[-20..20]^2`; `margin_plus_1bit_sign` lifts loop-exit accuracy **`+29.8 pp`** (`100.0%` vs `70.2%`); Law-5 serial DP picks `K=3` | **PASS** |
| **Lossless `k=1/2->4` Greedy Equivalence** (`200` prompts, `12,800` toks + offsets `0..4`) | **`0 / 12,800` mismatches** (`2.463×` verify-call reduction, `164` SAM hits on realistic; `0` mismatches on adversarial stress & forced offset `0..4` corruptions) | **PASS** |
| **Lossless Stochastic Rejection Sampling** (`norm(max(0, p-q))`) | Analytic `max TV = 1.40e-16` (`50` pairs incl. zeros in `q`); `100,000`-draw MC `TV = 0.00208`, `chi2(df=7) = 5.8485`; `0 / 512` coupled `q==p` rejects | **PASS** |
| **`TWCR-v1` `relu²` `XOR` Piano-Roll** (`23` MLP layers × `96` tiles = `2,208` bits) | **`106.21 B/tok`** (`83.15×` < FP32), **`0` decode bit errors**, confirms `1.0384×` sparse 1-tok XOR expansion (`flags.bit0=0` wins), boundary `Z = [3.984, 3.978, 4.007]` | **PASS** |
| **`LPI-320` Zero-Label Symmetry & Decoy Controls** | `H_128` involution `3.58e-7`, `det=-1` mirror `1.19e-6`, `1.3×/3.0×` gain `5.5e-4/1.2e-3`, `KG-335G-5` crosstalk `0.0`, token bijection exact `True`, shuffled decoy collapses `4.03 -> 1.23` | **PASS** |
| **AST & Hygiene Audit** (`9` source files) | `0` bare asserts, `0` host-path literals, `0` forbidden refs, `0` `__pycache__` | **PASS** |

---

## 4. Exact Reproduction & SHA-256 Digests (`dory2_sm86_kernels/SHA256SUMS` Verified OK)

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_sm86_kernels
make test-cpu   # CPU build + ASan/UBSan + 3-mode R4 (-I -B, -I -O -B, -I -B -W error) + 10k latency bench
make test-gpu   # Guarded RTX 3080 sm_86 parity + bandwidth + 124-layer CUDA-Graph bench (only when GPU idle)
sha256sum --check SHA256SUMS
```

| File | SHA-256 |
| :--- | :--- |
| `dory2_w4a16_gemv_sm86.cu` | `106c87fc698a84538d8fb7992afddede11fed3bfe75cdb2a66b6b9006537a5c7` |
| `dory2_w4a16.py` | `95199e9099a8f7acf5a750eecffb624d0b17e94e155eb730b0563c21bbaa4c1a` |
| `dory2_w4a16_triton.py` | `f9dc87f6867509b7416b5f18043e2b2a50e0b571927bdd61744591a54fcf005e` |
| `dory2_shapes.py` | `a7a2b49711fa2178a5d53db429c945c458031524be1045cdc809b80b43b3ecb1` |
| `suffix_draft.c` | `6578ff1b42d73c6f9ef9f4b3b49819d0e88031ea2d4a6b25472b41a8f7abc557` |
| `dory2_fast_draft.py` | `001940cc903909efb3f11a622d78f2838020022e2fec8638bebd30304c865d77` |
| `verify_cpu_r4.py` | `9a60f87d074af78a3dd0491228b57b81b719317d3892624ec070da1a28f07d15` |
| `bench_gpu_sm86.py` | `0bbcb4c9059a0262bd095b52d383e812a7550db218db3be9987c55dda6633615` |
| `CPU_R4_RESULTS.json` | `0c94074073870c8fbd3faae93877f5bf51c86020234232258a5f7bcab5800877` |
| `CPU_LATENCY_BENCH.json` | `a289f51da8fe42df0757117275a04f3cb8fc764d6da0b4cdbb043463853b5740` |
| `GPU_SM86_BENCH.json` | `ab50cc8b874c0064b7247450adcf13418eba26077f2001bc297fa429defe8745` |
