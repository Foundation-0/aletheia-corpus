# `WD-CSD v4` Live RTX 3080 (`sm_86`) `SOP-25` Postmortem & `WD-CSD v5` GQA-Union Spec

**Date:** 2026-12-26 | **Hardware:** NVIDIA GeForce RTX 3080 Laptop GPU (`8 GiB`, `sm_86`, `48` SMs, `354 GB/s` FlashAttention DRAM rate) | **Software:** PyTorch `2.15.0+cu132`, Triton `3.9.0`, `100 Hz` `nvml_counter` (`1.000` deadline hit rate, `0` failed reads) | **Safety/Audit:** `0` total certificate violations across all `18` sparse workload arms, `teardown_allocated_bytes = 0`, `EXIT_VRAM_MIB = 1.0625 < 50 MiB`.

## 1. Honest Live `SOP-25` Verdict: `v4` Lost to `v3` Everywhere

`WD-CSD v4` passed every mathematical, memory-safety, and end-to-end `"original_kv"` certificate check with **`0` violations** (`BLINDED_V4_R4_PASS_REPORT.md`, `GPU_BENCH_RESULTS_V4.json`), **and honestly lost to our own `v3` (`GPU_BENCH_RESULTS_V3.json`) on every tested length and on real `Dory-2.0-4B-BF16` Layer 5**:

- **`128K` (`synthetic_passkey`, `G=4`):** `v4_int8k_int4v` = **`717.21 us` (`2.115x`, `58.83 mJ`)** vs `v3 sparse_int8_cluster` = **`542.41 us` (`2.782x`, `45.61 mJ`)** — **`+174.80 us` slower (`-24.0%` speedup, `+29.0%` energy)**!
- **`INT4-V` Zero-Gain:** `v4_int8k_int4v` gather (`549.89 us`) saved **`0.00 us`** over `v4_int8_kv` (`549.89 us`) at `128K`, and was slightly slower at `64K` (`302.08` vs `299.01 us`), `8K` (`91.14` vs `89.06 us`), and `Dory L5` (`93.18` vs `91.14 us`).
- **`Dory-2.0-4B L5` (`8K`, `G=3`, real weights):** `v4_int8k_int4v` = **`236.03 us` (`0.525x`, `14.40 mJ`)** vs `v3 sparse_int8_cluster` = **`92.77 us` (`1.334x`, `7.23 mJ`)** — **`+143.26 us` slower (`2.54x` regression!)**.

### Complete Live RTX 3080 (`sm_86`) Comparison (`v3` vs `v4` vs FlashAttention-Only)

| Suite / `N` (`G`, Dense BF16 KV) | Arm | Median (`us`) | Speedup vs Flash | `scr / cmp / q / gth / red` (`us`) | Energy (`mJ`) | Power (`W`) | Active `G*p` | Logical KV (`MB`) | Gather BW (`GB/s`) |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|
| `synth 8K` (`G=4`, `33.55 MB`) | `Flash BF16` | `122.58` | `1.000x` | — | `10.03` | `82.0` | `100.0%` | `33.55` | `273.7` |
| `synth 8K` | `v3 int8` | **`90.93`** | **`1.359x`** | `29.7 / 24.6 / — / 80.7 / 5.1` | **`6.95`** | `80.8` | `72.90%` | `12.23` | `151.6` |
| `synth 8K` | `v4 bf16` | `223.03` | `0.550x` | `33.6 / 25.6 / 21.5 / 115.7 / 8.2` | `13.93` | `61.8` | `72.75%` | `24.41` | `211.0` |
| `synth 8K` | `v4 int8_kv` | `230.81` | `0.531x` | `32.8 / 23.6 / 20.5 / 89.1 / 8.2` | `12.32` | `55.5` | `72.90%` | `12.23` | `137.3` |
| `synth 8K` | `v4 int8k_int4v` | `233.88` | `0.524x` | `33.8 / 23.6 / 20.4 / 91.1 / 8.2` | `11.36` | **`47.8`** | `72.90%` | `9.17` | `100.7` |
| `synth 16K` (`G=4`, `67.11 MB`) | `Flash BF16` | `208.08` | `1.000x` | — | `16.94` | `81.0` | `100.0%` | `67.11` | `322.5` |
| `synth 16K` | `v4 bf16` | `228.76` | `0.910x` | `41.0 / 20.5 / 21.5 / 195.6 / 13.3` | `18.81` | `85.5` | `83.25%` | `55.87` | `285.7` |
| `synth 16K` | `v4 int8_kv` | `233.98` | `0.889x` | `38.9 / 18.4 / 19.6 / 134.1 / 11.3` | `18.09` | `80.4` | `83.69%` | `28.08` | `209.3` |
| `synth 16K` | `v4 int8k_int4v` | `266.34` | `0.781x` | `38.9 / 20.5 / 21.5 / 135.2 / 11.3` | `18.35` | `75.7` | `83.69%` | `21.06` | `155.8` |
| `synth 32K` (`G=4`, `134.22 MB`) | `Flash BF16` | `397.52` | `1.000x` | — | `33.02` | `82.0` | `100.0%` | `134.22` | `337.6` |
| `synth 32K` | `v3 int8` | **`160.75`** | **`2.459x`** | `45.0 / 9.2 / — / 143.4 / 8.2` | **`13.40`** | `84.0` | `49.90%` | `33.49` | `233.6` |
| `synth 32K` | `v4 int8k_int4v` | `247.27` | `1.608x` | `53.2 / 7.2 / 20.7 / 158.7 / 16.4` | `20.03` | `81.9` | `49.90%` | `25.12` | `158.2` |
| `synth 64K` (`G=4`, `268.44 MB`) | `Flash BF16` | `766.98` | `1.000x` | — | `63.36` | `81.2` | `100.0%` | `268.44` | `350.0` |
| `synth 64K` | `v3 int8` | **`284.88`** | **`2.664x`** | `66.6 / 11.3 / — / 221.2 / 11.3` | **`23.82`** | `83.4` | `50.22%` | `67.40` | `304.7` |
| `synth 64K` | `v4 int8_kv` | `394.85` | `1.942x` | `80.0 / 10.2 / 4.1 / 299.0 / 24.6` | `33.93` | `85.9` | `50.22%` | `67.40` | `225.4` |
| `synth 64K` | `v4 int8k_int4v` | `395.37` | `1.940x` | `82.9 / 9.2 / 4.1 / 302.1 / 23.6` | `33.07` | `84.0` | `50.22%` | `50.55` | `167.3` |
| `synth 128K` (`G=4`, `536.87 MB`) | `Flash BF16` | `1517.06` | `1.000x` | — | `123.99` | `80.2` | `100.0%` | `536.87` | `353.9` |
| `synth 128K` | `v3 bf16` | `809.47` | `1.864x` | `97.3 / 18.4 / — / 706.6 / 10.2` | `67.63` | `83.1` | `47.42%` | `254.61` | **`360.3`** |
| `synth 128K` | `v3 int8` | **`542.41`** | **`2.782x`** | `106.5 / 20.5 / — / 425.0 / 11.3` | **`45.61`** | `83.6` | `47.73%` | `128.12` | **`301.5`** |
| `synth 128K` | `v4 bf16` | `951.60` | `1.594x` | `140.3 / 18.4 / 4.1 / 783.4 / 24.6` | `82.06` | `85.2` | `47.42%` | `254.61` | `325.0` |
| `synth 128K` | `v4 int8_kv` | `718.03` | `2.113x` | `139.2 / 18.4 / 4.1 / 549.9 / 24.6` | `59.24` | `81.9` | `47.73%` | `128.12` | `233.0` |
| `synth 128K` | `v4 int8k_int4v` | `717.21` | `2.115x` | `138.2 / 18.4 / 4.1 / 549.9 / 24.6` | `58.83` | `81.4` | `47.73%` | `96.09` | **`174.7`** |
| `Dory L5 8K` (`G=3`, `33.55 MB`) | `Flash BF16` | `123.90` | `1.000x` | — | `10.45` | `84.0` | `100.0%` | `33.55` | `270.8` |
| `Dory L5 8K` | `v3 int8` | **`92.77`** | **`1.334x`** | `32.6 / 25.6 / — / 90.1 / 6.1` | **`7.23`** | `81.9` | **`105.66%`** | `17.73` | `196.7` |
| `Dory L5 8K` | `v4 bf16` | `225.81` | `0.549x` | `32.8 / 25.7 / 20.5 / 122.9 / 8.4` | `16.46` | `76.2` | `105.37%` | `35.36` | `287.7` |
| `Dory L5 8K` | `v4 int8_kv` | `229.38` | `0.540x` | `31.7 / 24.5 / 19.5 / 91.1 / 8.2` | `13.35` | **`60.1`** | `105.66%` | `17.73` | `194.5` |
| `Dory L5 8K` | `v4 int8k_int4v` | `236.03` | `0.525x` | `32.8 / 26.5 / 20.5 / 93.2 / 8.2` | `14.40` | `62.7` | `105.66%` | `13.30` | `142.7` |

*(Roofline accounting note: `WD_CSD_V4_BRAID_PLAN.md` mistakenly divided active `128K` KV bytes by `G=4` (`64 MB / 32 MB`), forgetting that `v3`/`v4` gather independently per query head `H_q=32`. The exact logical per-head active KV traffic at `128K` is `254.61 MB` BF16 / `128.12 MB` INT8 — proving `v3 sparse_bf16` gather (`360.3 GB/s`) was **already at 101.8% of FlashAttention's DRAM roofline** and `v3 sparse_int8` (`301.5 GB/s`) was at **85.2%**!)*

---

## 2. `SOP-27` Recursive Why-Peel: All 5 Microsecond-Level Root Causes (Proved via CPU Timing + `ptxas -v` PTX Dissection)

### Why #1 — `91x` Host Validation Stall (`108.39 us/call`) Starved the GPU at `8K`, `16K`, and `Dory L5`
- **Observation:** At `8K` and `Dory L5`, `v4_bf16`, `v4_int8_kv`, and `v4_int8k_int4v` all hit a hard **`223–236 us` wall-clock floor** even while `gather_us` dropped `23–26%` (`122.9 -> 91.1 us` on Dory L5 — matching `v3`'s `90.1 us`!). Meanwhile GPU power collapsed from `82 W` (`v3`/Flash) to **`47.8–60.1 W`**!
- **Root Cause (Measured on CPU, 2,000-call average):**
  - `v3._versions(...)`: **`1.19 us/call`**
  - `v4._validate_index(idx)` (recomputing BLAKE2b MAC over structural metadata + tensor `_version`s): **`35.96 us/call`**
  - `v4._validate_workspace(ws, readonly=16 tensors)` (pairwise `O(W*R)` byte-span overlap checks over `13` workspace + `16` read-only tensors): **`72.43 us/call`**
  - **Total `v4` Python validation alone: `108.39 us/call`**, PLUS `5` separate ungraphed Triton kernel launches (`~100–120 us`) = **`~220–235 us` host-dispatch floor**! Inside `measure()` (`10` back-to-back calls per event window), the GPU sat idle ~45% of the time waiting for Python to enqueue the next decode!

### Why #2 — `INT4-V` (`MODE=3`) Emitted the Exact Same `64` Scalar `ld.global.b8` Instructions as `INT8-KV` (`0.00 us` Gain!)
- **Observation:** At `128K`, `v4_int8k_int4v` (`96.09 MB` KV) took **`549.888 us`** — identical to the third decimal place with `v4_int8_kv` (`128.12 MB`, `549.888 us`) — collapsing effective gather BW from `233.0` to **`174.7 GB/s`** (`49.4%` of Flash)!
- **PTX Dissection Proof (`triton.compile` + `ptxas -v -arch=sm_86`, CPU-only):**

| Kernel (`N=131072, D=128, BC=32, 4 warps`) | Regs | Spills | Smem | Max CTAs/SM (`sm_86`) | Launched CTAs/SM | Global Load PTX Histogram |
|---|---:|---:|---:|---:|---:|---|
| `v3_gather_m1` (`INT8-KV`) | **`95`** | `0` | `128 B` | **`5` (`20` warps)** | **`5`** (`grid=(32,64)`) | `ld.global.b8: 64`, `b32: 5`, `b16: 2` |
| `v4_gather_m0` (`BF16`) | `95` | `0` | `128 B` | `5` (`20` warps) | **`2`** (`NUM_CTAS=96`) | `ld.global.b16: 66`, `b32: 7` |
| `v4_gather_m1` (`INT8-KV`) | `111` | `0` | `128 B` | `4` (`16` warps) | **`2`** (`NUM_CTAS=96`) | `ld.global.b8: 64`, `b32: 9`, `b16: 2` |
| `v4_gather_m3` (`INT8-K / INT4-V`) | **`127`** | `0` | `128 B` | `4` (`16` warps) | **`2`** (`NUM_CTAS=96`) | **`ld.global.b8: 64`**, `b32: 10`, `b16: 2` |
| `v4_screen` | `128` | `0` | `128 B` | `4` (`16` warps) | `2` (`96` CTAs) | — |
| `v4_reduce` (`MAX_TILES=128`) | `40` | `0` | `16 B` | `12` | `0.67` (`32` CTAs) | — |

- **Two stacked PTX bugs:**
  1. **Zero 128-bit vectorization anywhere:** Passing runtime `i32` inner strides (`skd, svd`) prevented Triton from proving contiguity (`stride=1`), so both `v3` and `v4` emitted **`64` scalar `ld.global.b8` instructions per thread** (`32` for `K`, `32` for `V`) instead of vectorized `ld.global.v4.b32` (`LDG.E.128`)!
  2. **Duplicate byte loads in `MODE=3` (`wd_csd_v4_triton.py:271-275`):** Indexing packed `uint8` `V` with `d_half = d >> 1` (`[0, 0, 1, 1, ..., 63, 63]`) issued **the exact same `32` `ld.global.b8` instructions** as `INT8-V`, fetching every packed byte twice, while nibble shift/mask/zero-point arithmetic drove register usage from `111 -> 127`!

### Why #3 — Persistent `NUM_CTAS=96` Cut Active Residency `2.5x`, While `CHUNK_C=8` Fragmented `128K` into `1,334` Tiles (`+124.9 us` Gather + `+13.3 us` Reduce)
- On RTX 3080 (`48` SMs, `65,536` regs/SM, `256`-reg/warp granule), `v3_gather_m1` (`95 regs` -> `12,288` regs/CTA, `grid=(32, 64)`) keeps **`5 CTAs/SM` (`20` warps/SM)** resident to hide indirect-gather DRAM latency.
- `v4_persistent_gather` hard-capped launch concurrency at **`NUM_CTAS = 96` (`2.0 CTAs/SM = 8` warps/SM)** — sacrificing **`60%` of `v3`'s resident warps** right inside a scalar-load latency-bound loop (`v4_int8_kv` regressed `425.0 -> 549.9 us`, `+124.9 us`)!
- Simultaneously, shrinking `CHUNK_C` from `16` (`v3`) to `8` (`v4`) and doubling `MAX_TILES` (`64 -> 128`) exploded `128K` into **`1,334` persistent tiles** (~4x `v3`'s split count): each tile re-executed the `O(ROWS)` prefix lookup, reloaded `Q` and `origin`, and wrote `Part/M/Z` (`683 KB`), doubling `reduce_us` (`11.26 -> 24.58 us`, `+13.3 us`)!
- In `v4_screen`, adding per-cluster `c_ok/r_ok` `kv_bad` reductions and per-`g` `q_raw` sanitization inside the inner `C` loop added **`+31.7 us`** at `128K` (`106.50 -> 138.24 us`).

### Why #4 — Per-Query-Head Gather Amplifies KV Traffic by `G*p` (`105.7%` of Dense KV on `Dory L5`!)
- `v3` and `v4` share KV loads during `screen` but still gather KV **independently per query head** (`H_q = 32` for `G=4`; `H_q = 24` for `G=3`).
- Whenever $G \cdot p$ approaches or exceeds `100%` (as on real `Dory L5`, where $G \cdot p = 3 \times 35.22\% = 105.66\%$), per-head gather reads **MORE clusters than a dense GQA kernel**!

### Why #5 — Bonus Discovery: `v4`'s Cluster-Minimum Anchor (`lo = mid - width - pad`) Wastes Huge Sound Pruning Slack
- `wd_csd_v4_triton.py:125` computes `lo = (mid - width) - pad`, a lower bound on the cluster **minimum** logit $\min_{t \in c}(q \cdot k_t)$.
- Yet pruning soundness only requires $\text{anchor} \le \max_{t} (q \cdot k_t)$, and for every cluster $c$ whose tokens are all live, the **exact mean inequality** gives:
  $$\max_{t \in c} (q \cdot k_t) \ge \frac{1}{|c|} \sum_{t \in c} (q \cdot k_t) = q \cdot \mu_{\text{exact}} \ge q \cdot \mu_{\text{bf16}} - \left(2^{-8}\sum_{j=1}^D |q_j \mu_{\text{bf16},j}| + 2^{-133}\|q\|_1\right)\cdot\text{scale}$$
- Because `tl.sum(tl.abs(prod), 1) * scale` is **already computed** for `mag` in `screen_split`, replacing `lo_anc` (for anchor only; per-token `lb` audit stays `mid - width - pad`) with `lo_mean = mid - (2^-8 * abs_dot + 2^-133 * ||q||_1 * scale) - pad` on fully live clusters costs **zero extra memory/DRAM**, remains **100% mathematically sound** (verified `min_anchor_slack > 0` in FP64 on every head below), and eliminates `4.4x–8.4x` active clusters on wide-radius workloads!

---

## 3. Exact CPU-Only Empirical Measurement: GQA Union $p_\cup$ vs $G \cdot p$ & `v5` Mean-Anchor (`gqa_union_cpu_measurements.json`)

Measured strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`) using the exact `wd_csd_v4_triton.py:113-125` FP32 screen math (`BC=32, D=128, margin=20.0`).
*RNG provenance note:* `dory2_4b_l5_nope` uses exact deterministic CPU checkpoint weights and matches `GPU_BENCH_RESULTS_V4.json` **bit-for-bit** (`64.876%` BF16, `64.779%` INT8K/INT4V); `synthetic_passkey` uses CPU MT19937 RNG (same generative distribution as CUDA Philox in `GPU_BENCH_RESULTS_V4.json`, so exact per-seed draw percentages vary slightly, e.g. `10.46%` CPU vs `11.93%` GPU at `128K`).

| Workload (`N`, `G`, `C`) | Anchor Mode | Pruned | Per-head $p$ | Per-head $G \cdot p$ | Union $p_\cup$ | Reuse $\frac{G p}{p_\cup}$ | KV DRAM Save | Imbalance $\text{max}/\text{mean}$ (`head -> union`) | FP64 Min Anchor Slack |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `synth 8K` (`G=4, 256`) | `v4` min-anc | `84.01%` | `15.99%` | `63.97%` | **`55.81%`** | `1.146x` | `12.75%` | `5.64 -> 1.63` | `+17.341` |
| `synth 8K` (`G=4, 256`) | `v5` mean-anc | **`96.33%`** | **`3.67%`** | `14.70%` | **`14.65%`** | `1.003x` | `0.33%` | `13.61 -> 3.63` | **`+2.095`** |
| `synth 16K` (`G=4, 512`) | `v4` min-anc | `88.34%` | `11.66%` | `46.63%` | **`40.62%`** | `1.148x` | `12.88%` | `5.50 -> 1.82` | `+16.356` |
| `synth 16K` (`G=4, 512`) | `v5` mean-anc | **`98.61%`** | **`1.39%`** | `5.57%` | **`5.35%`** | `1.041x` | `3.95%` | `10.53 -> 3.00` | **`+2.117`** |
| `synth 32K` (`G=4, 1024`) | `v4` min-anc | `84.79%` | `15.21%` | `60.83%` | **`52.61%`** | `1.156x` | `13.51%` | `5.09 -> 1.48` | — |
| `synth 32K` (`G=4, 1024`) | `v5` mean-anc | **`97.72%`** | **`2.28%`** | `9.13%` | **`9.00%`** | `1.015x` | `1.47%` | `11.55 -> 2.97` | — |
| `synth 64K` (`G=4, 2048`) | `v4` min-anc | `85.97%` | `14.03%` | `56.10%` | **`49.77%`** | `1.127x` | `11.28%` | `5.76 -> 1.64` | — |
| `synth 64K` (`G=4, 2048`) | `v5` mean-anc | **`97.57%`** | **`2.43%`** | `9.72%` | **`9.64%`** | `1.008x` | `0.82%` | `12.52 -> 3.18` | — |
| `synth 128K BF16` (`G=4, 4096`) | `v4` min-anc | `89.63%` | `10.37%` | `41.49%` | **`37.92%`** | `1.094x` | `8.60%` | `7.54 -> 2.16` | — |
| `synth 128K BF16` (`G=4, 4096`) | `v5` mean-anc | **`98.10%`** | **`1.90%`** | `7.61%` | **`7.56%`** | `1.006x` | `0.60%` | `14.99 -> 3.82` | — |
| `synth 128K I8K/I4V` (`G=4, 4096`) | `v4` min-anc | `89.54%` | `10.46%` | `41.86%` | **`38.22%`** | `1.095x` | `8.68%` | `7.46 -> 2.14` | — |
| `synth 128K I8K/I4V` (`G=4, 4096`) | `v5` mean-anc | **`98.10%`** | **`1.90%`** | `7.61%` | **`7.57%`** | `1.006x` | `0.64%` | `14.93 -> 3.80` | — |
| **`Dory L5 8K BF16` (`G=3, 256`)** | `v4` min-anc | `64.88%` | `35.12%` | **`105.37%`** | **`69.63%`** | **`1.513x`** | **`33.92%`** | **`2.80 -> 1.44`** | `+0.171` |
| **`Dory L5 8K BF16` (`G=3, 256`)** | `v5` mean-anc | `65.14%` | `34.86%` | `104.59%` | **`69.48%`** | **`1.505x`** | **`33.57%`** | **`2.82 -> 1.44`** | **`+0.102`** |
| **`Dory L5 8K I8K/I4V` (`G=3, 256`)** | `v4` min-anc | `64.78%` | `35.22%` | **`105.66%`** | **`69.78%`** | **`1.514x`** | **`33.96%`** | **`2.79 -> 1.43`** | `+0.224` |
| **`Dory L5 8K I8K/I4V` (`G=3, 256`)** | `v5` mean-anc | `65.07%` | `34.93%` | `104.78%` | **`69.58%`** | **`1.506x`** | **`33.60%`** | **`2.82 -> 1.44`** | **`+0.104`** |

### Key Empirical `SOP-25` Takeaways from the Union Sweep
1. **Real LLM (`Dory L5`, `G=3`) vs Synthetic Passkey (`G=4`):**
   - `inputs_synthetic_passkey` draws `chosen = torch.randint(c, (group,))` — **`4` independent uniform random targets per KV group** — capping union reuse to `1.09–1.16x` (`8.6–13.5%` KV save under `v4` anchor).
   - On **real `Dory 2.0 4B L5` projections**, all `G=3` query heads read the same hidden state $x_t$ through trained $W_Q^{(g)}$, pushing `G*p` to **`105.66%`** (worse than dense!) while GQA-union compresses it to **`p_U = 69.78%`** (**`1.514x` reuse = `33.96%` real KV DRAM cut**!).
2. **Even at low overlap, GQA-union crushes straggler imbalance by `2.0x–3.5x`:** `max/mean` drops `7.46x -> 2.14x` at `128K` and `2.79x -> 1.43x` on `Dory L5`, while shrinking the number of compacted worklists `G×` (`32 -> 8` rows)!
3. **BF16-safe mean-anchor (`lo_mean`) is strictly complementary:** It gives a `5.5x` active-cluster cut on `synthetic_passkey` (`128K`: `10.46% -> 1.90%`) with `min_anchor_slack = +2.09` (`0` violations) and `+0.3%` on `Dory L5` (`+0.104`), while **GQA-Union + Vectorized `INT8-K / INT4-V` + CUDA Graph** carries real-weight `Dory L5` unconditionally!

---

## 4. `WD-CSD v5` Architecture & Quantitative RTX 3080 (`sm_86`) Roofline Spec

`WD-CSD v5` eliminates all 5 `v4` regressions without weakening a single certificate guarantee:

1. **Zero-Overhead Graph-Captured Execution (`-108 us` Python tax -> `~5 us` launch):**
   - Seal/validate `ClusterIndexV5` MAC + `DecodeWorkspaceV5` disjointness **once at bind / `capture_graph()` time** (returning an immutable `BoundDecodeGraphV5` handle pinned to fixed buffer addresses), plus an O(1) eager fast-path checking only integer tensor `_version` tuples (`~1.2 us`, matching `v3`).
   - Run all stages inside a single CUDA Graph replay (`0` Python dispatch bubbles, `0` `47.8 W` GPU starvation at `8K` / `Dory L5`!).
2. **True Vectorized `128-bit` Coalesced `INT8-K / INT4-V` (`64 × ld.global.b8` -> `6 × ld.global.v4.b32`!):**
   - Enforce contiguous inner dimension (`skd = 1, svd = 1` as `tl.constexpr`, `tl.max_contiguous(..., 16)`, `tl.multiple_of(..., 16)`).
   - Pack `V` as `[B, Hkv, N, D//2]` (`uint8`, low nibble = `d in [0, D/2)`, high nibble = `d in [D/2, D)` — split-half packing instead of even/odd interleaving!) so the gather kernel loads `vp = tl.load(V + ... + d_half)` with **contiguous `d_half = tl.arange(0, D//2)` (`2 × ld.global.v4.b32` per cluster!)**, unpacks `v_lo = (vp & 15) * vs + vz` and `v_hi = (vp >> 4) * vs + vz` in registers, and accumulates directly into `(acc_lo[D//2], acc_hi[D//2])` with zero shuffle!
   - **Compile gate requirement (blocking):** `ptxas -v` MUST confirm `0` spills, **`<= 96` regs/thread** (`>= 5` CTAs/SM), and `ld.global.v4.b32` (or `cp.async.cg.shared.global`) with `0` `ld.global.b8` in gather; include `(MASKED=False, AUDIT=True)` screen specialization per R4 Minor Note #1.
3. **`v3`-Style Adaptive Split-K over `Hkv` Union Worklists (`grid = (B * Hkv, MAX_SPLITS=64)`, `CHUNK_C=16`):**
   - Drop `v4`'s `NUM_CTAS=96` cap (`2 CTAs/SM`) and `CHUNK_C=8` `1,334`-tile fragmentation; launch `grid = (B * Hkv, MAX_SPLITS=64)` (`512` max CTAs across `48` SMs -> saturates `>= 4–5 CTAs/SM`, `16–20` warps/SM; unused splits exit in 2 instructions; `reduce` loops over `<= 64` splits in `<= 10 us`).
4. **GQA `G×1` Union-Tile Gather with Exact `G`-Bit Per-Head Activity Mask (Zero Pruning Loss):**
   - `compact_union_v5` (`grid = (B * Hkv,)`) writes `(UnionIds[kv, :], UnionBits[kv, :], UnionCount[kv])` where bit `g` of `UnionBits` is `(hi[g, c] >= tau[g])` — exact bit-equivalence to per-head pruning!
   - Each gather CTA holds `Q[kv*G : kv*G + G]` (`G = 3` or `4` vectors) resident in registers/smem, loads each union cluster `K[cid]` (`4 KB`) and `V[cid]` (`2 KB`) **once**, and updates `(m[g], z[g], acc[g])` strictly for heads with `(hbits >> g) & 1 == 1` (masking inactive heads so zero rounding error leaks across heads).
   - *Register-pressure safeguard:* If holding `G=4` full FP32 `acc[D]` vectors in Triton registers exceeds `96` regs (spilling), store `acc[G, D]` in `2 KB` per-CTA shared memory (`4 * 128 * 4 B = 2048 B`, allowing `>= 5` CTAs/SM within `100 KB` smem!) or stage `G=2` sub-tiles (`2` heads/CTA -> `16` worklists, still capturing `50–70%` of union reuse at `<= 96` regs). Measure both in Phase A `ptxas -v` before live GPU!
5. **BF16-Safe Mean-Anchor (`lo_mean`) in `screen_split_v5`:**
   - For every fully live cluster (`(c + 1) * BC <= length`, or unmasked tail), use `lo_anc = mid - (2^-8 * abs_dot + 2^-133 * ||q||_1 * scale) - pad` for `anchor` computation (keeping `lo = mid - width - pad` for per-token `lb` interval audit and partially masked tail clusters).
   - Move `Q` finiteness check once per CTA (outside the `C` loop) and keep `v3`'s lean `screen` loop (`~100–106 us` at `128K`, `~28–30 us` at `8K`).

### Quantitative RTX 3080 (`sm_86`) Roofline Predictions & Falsification Gates for `WD-CSD v5`

| Workload (`I8K/I4V`, `0` violations) | Flash (`us`) | `v3 int8` (`us`) | `v4 i8k/i4v` (`us`) | `v5` Active KV DRAM (`MB`) | `v5` Stage Budget (`scr+cmp / gth / red`, `us`) | `v5` Predicted Total (`us`) | Predicted Speedup vs Flash (vs `v3`) | Falsification Gate |
|---|---:|---:|---:|---:|---|---:|---:|---|
| **`Dory L5 8K` (`G=3`)** | `123.9` | `92.8` (`1.33x`) | `236.0` (`0.53x`) | **`8.75 MB`** (`0.26x` dense, `0.49x` `v3`) | `30 / 32–38 / 6` (graphed) | **`68–74 us`** | **`1.67–1.82x`** (`1.25–1.36x` vs `v3`) | Must beat `v3` (`< 80 us`, `>= 1.55x`) |
| **`synth 128K` (Mode A: `v4` anchor)** | `1517.1` | `542.4` (`2.78x`) | `717.2` (`2.12x`) | **`87.8 MB`** (`0.69x` `v3`) | `108 / 275–295 / 10` (graphed) | **`393–413 us`** | **`3.67–3.86x`** (`1.31–1.38x` vs `v3`) | Must beat `v3` (`<= 430 us`, `>= 3.5x`) |
| **`synth 128K` (Mode B: `+ lo_mean`)** | `1517.1` | `542.4` (`2.78x`) | `717.2` (`2.12x`) | **`15.2 MB`** (`0.12x` `v3`) | `105 / 60–85 / 8` (graphed) | **`173–198 us`** | **`7.66–8.77x`** (`2.74–3.14x` vs `v3`) | Must clear `<= 230 us` (`>= 6.5x`) at `0` violations |

*Falsification rule:* Build `v5` under `0` spills / `0` `ld.global.b8` / `<= 96` regs via `ptxas -v` and `0` FP64 certificate violations (both Mode A and Mode B reported separately so synthetic mean-anchor gains are never conflated with architectural GQA-union + vectorized `INT4-V` gains). If `v5` Mode A misses `<= 430 us` at `128K` or `< 80 us` on `Dory L5`, publish the exact measured gap verbatim without moving the gate.
