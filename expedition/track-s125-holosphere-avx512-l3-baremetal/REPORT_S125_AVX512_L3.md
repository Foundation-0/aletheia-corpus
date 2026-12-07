# Track S125 (`EXP-Q30b`): Zero-Dependency C11 + Intel AVX-512 VNNI L3-Resident `HoloSphere-V3 15M` Bare-Metal CPU Engine

- **Preregistration:** `PREREG-W14` (`SHA-256 = 871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e`)
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU contention, zero external library dependencies beyond C11 libc/libm/pthread.
- **Host Silicon:** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (`8C/16T`, `AVX-512F/BW/VL/VBMI/VNNI/VPOPCNTDQ`, **`24 MiB` L3 cache**), `gcc (GCC) 16.2.1 20260810`, Linux `7.2.15-1-omarchy`.
- **Headline Verdicts (Honest Law-4 Grading):**
  - **`G1` (Exact FP64 Parity, Multi-Thread Determinism, Sanitizers, & Live SECDED):** **`CONFIRMED`** (`max_abs_logit_diff = 1.079e-7 <= 1e-5`, `max_abs_hidden_diff = 1.503e-8`, `8/8` greedy tokens identical, `0.0` ULP bit-exact across `scalar 1T == avx512 1T == avx512 4T == avx512 8T == 2 MiB == UBSan+ASan`).
  - **`G2` (L3-Resident Footprint `< 12 MiB` & AVX-512 VNNI Speedup `>= 1.5x`):** **`CONFIRMED`** (`9,447,424 B = 9.010 MiB = 37.54%` of `24 MiB` L3; **`3.8302x`** speedup at `1T` `115.47 -> 442.27 tok/s` and **`2.4078x`** speedup at `8T` `318.51 -> 766.91 tok/s`, peak `913.70 tok/s`).
  - **Honest `2 MiB` Huge-Page Gate (`4 KiB MADV_NOHUGEPAGE` vs `2 MiB MADV_HUGEPAGE` vs Empirical 12-Run A/A Noise Floor):** **`NEUTRAL / L3-ABSORBED`** at **both `1T` (`+2.14%` median / `+0.99%` paired, `2/6` wins vs `11.98%` A/A floor) and `8T` (`-1.69%` median / `-1.83%` paired, `1/6` wins vs `31.43%` A/A floor)**.

---

## 1. Architecture & Exact `VPDPBUSD` + `VPOPCNTQ` Implementation

`holosphere_v3_avx512.c` implements the full `HoloSphere-V3 15M` step pipeline (`D=512, H=16, head_dim=32, L=6, d_ff=800, V=256` tied `FWHT_256 x bent4` `0 B` LM head + `ByteConv4` + `V_ring` (`K=8`) + SFU-free bounded `CayleySU2` + `S_fast` Woodbury rank-1 update + `SwiGLU`):

1. **Exact `A_16 Block-H4` `VPDPBUSD` Equivalence:** Because `H_4` is symmetric orthogonal (`H_4^T = H_4`), pre-applying `H_4` once to activation `x` and quantizing per 32-element group to signed `int8` (`xq in [-127, +127]`) converts each signed `int4` weight nibble `c in [-8, +7]` into `u = c + 8 in [0, 15]` via a single 512-bit `vpxorq(..., 0x88)`. One `_mm512_dpbusd_epi32` (`vpdpbusd`) executes `64` exact `u8 * s8` MACs into `int32` accumulators; subtracting `8 * sum(xq[g32])` recovers the bit-exact signed inner product with zero `int32` overflow.
2. **Inline Hardware `[16, 11, 4]` SECDED Syndrome Check:** Every 64-byte cacheline (`8` `uint64_t` codewords = `128` weights) is verified inline in-register via `_mm512_popcnt_epi64` (`vpopcntq`), branching to exact single-bit SEC heal / double-bit DED flag only on non-zero syndrome.
3. **Deterministic Row-Partitioned Thread Pool:** Persistent `pthread` workers (`1T`, `4T`, `8T`) partition GEMV output rows with strict sequential per-group FP32 accumulation, guaranteeing bit-exact `FNV-1a` parity across all thread counts and backends.

| Build / ISA / Parity Check | Measured Result | Gate |
|---|---|---|
| `gcc -O3 -march=native -std=c11 -Wall -Wextra -Werror` | `0` warnings, `0` errors | PASS |
| `gcc -O1 -g -fsanitize=undefined,address` (`4T` trace) | `EC=0`, `0` sanitizer errors | PASS |
| `objdump -d` emitted AVX-512 instructions | `vpdpbusd=4`, `vpopcntq=10`, `vpermt2d=7` | PASS |
| Multi-config bit-exact `FNV-1a` (`scalar/avx512/1T/4T/8T/2M/UBSan`) | `logits=6fc017bea5754bb1`, `hidden=3a65e5960be737a7` | PASS |
| Independent full-`15M` NumPy FP64 oracle (`"HoloSphe"`, `8` tok) | `max_abs_logit_diff = 1.079e-7`, `hidden = 1.503e-8`, `8/8` greedy match | `<= 1e-5` PASS |
| `[16, 11, 4]` SECDED self-test & runtime faults | `0` pack errors, `0` runtime faults, `16/16` SEC heal, `120/120` DED catch | PASS |

---

## 2. L3-Resident Footprint vs `llm.asm/02-baremetal-os` (`W14-OBS-2`)

| Component | Exact Bytes | MiB | Share of `24 MiB` L3 |
|---|---:|---:|---:|
| Weights (`54` `A_16` matrices + `conv_w`, `w_q_fast`, `omega_scale`; `0 B` emb/LM head) | `8,837,120 B` | `8.4277 MiB` | `35.115%` |
| $O(1)$ Persistent State (`conv_ring`, `S_fast`, `U_state`, `k_ring`, `v_ring`; `0 B/tok` KV growth) | `610,304 B` | `0.5820 MiB` | `2.425%` |
| **Total Live Resident Arena** | **`9,447,424 B`** | **`9.0098 MiB`** | **`37.541%` (`< 12 MiB` Gate PASS)** |

Whereas `llm.asm/02-baremetal-os` (`Qwen3-0.6B`) spans `~1.06 GiB` (`614 MiB` weights + `449 MiB` KV arena, `>272,000` `4 KiB` pages -> DRAM/TLB-bound), `HoloSphere-V3 15M` fits inside `37.54%` of the `i9-11900H`'s `24 MiB` L3 cache (`~2,307` `4 KiB` pages / `5` `2 MiB` pages).

---

## 3. Empirical A/A Noise Floor (`PR #11`) & Interleaved `ctl/cand/ctl` Benchmarks

Host THP configuration disclosure: Linux `7.2.15-1-omarchy` runs with `/sys/kernel/mm/transparent_hugepage/enabled = [always] madvise never`, `defrag = [madvise]`, and fragmented live multi-tenant buddy allocator (`buddyinfo` `zone Normal` `order-9 = 0`, `HugePages_Total = 0`). To prevent `THP=[always]` from confounding the `4 KiB` baseline, the engine calls explicit `madvise(MADV_NOHUGEPAGE)` (`4 KiB`) vs `madvise(MADV_HUGEPAGE)` (`2 MiB`) on a `2 MiB`-aligned anonymous `mmap` prior to first-touch and audits `/proc/self/smaps` `AnonHugePages` on every single run (`0 kB` on every `4 KiB` run; `2,048 kB` at `1T` and `10,240 kB` median = `100%` of the `10 MiB` arena at `8T` on `2 MiB` runs).

### 3.1 Back-to-Back A/A Control Noise Floor (`12` Runs Each, `4 KiB MADV_NOHUGEPAGE`)

| Config | Runs | Median `tok/s` | Mean ± Stdev | CV% | IQR% | Max Spread% | Noise Floor (`max(2*CV, IQR, 2%)`) | Naive A/B/A False Wins (`/10` sliding) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `avx512 1T (4 KiB)` | `12` | `468.030` | `473.715 ± 28.366` | `5.988%` | `8.367%` | `20.580%` | **`11.976%`** | `1 / 10` |
| `avx512 8T (4 KiB)` | `12` | `745.065` | `730.223 ± 114.772` | `15.717%` | `16.534%` | `57.551%` | **`31.435%`** | `0 / 10` |

*(Elevated multi-tenant laptop thermal/turbo jitter across concurrent swarm workers is directly captured by the empirical A/A noise floor—proving why single-pair micro-benchmarks produce false positives.)*

### 3.2 Interleaved `ctl / cand / ctl` Comparisons (`6` Triples = `18` Fresh Runs Each)

| Comparison (`ctl` vs `cand`) | `ctl` Median (`tok/s`) | `cand` Median (`tok/s`) | Median Speedup | Median Delta% | Paired Delta% (Min..Max) | Triples `cand > both ctl` | `smaps` HugePages (`ctl` vs `cand`) | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `scalar 1T` vs `avx512 1T` (`4 KiB`) | `115.470` | **`442.270`** | **`3.8302x`** | `+283.02%` | `+306.25%` (`+205.08%..+308.91%`) | **`6 / 6`** | `0 kB` vs `0 kB` | **`CONFIRMED`** |
| `scalar 8T` vs `avx512 8T` (`4 KiB`) | `318.510` | **`766.910`** | **`2.4078x`** | `+140.78%` | `+135.49%` (`+124.17%..+226.73%`) | **`6 / 6`** | `0 kB` vs `0 kB` | **`CONFIRMED`** |
| `4 KiB` vs `2 MiB` (`avx512 1T`) | `441.805` | `451.260` | `1.0214x` | `+2.14%` | `+0.99%` (`-0.29%..+27.12%`) | `2 / 6` | `0 kB` vs `2,048 kB` (`20%`) | **`NEUTRAL / L3-ABSORBED`** |
| `4 KiB` vs `2 MiB` (`avx512 8T`) | `718.325` | `706.185` | `0.9831x` | `-1.69%` | `-1.83%` (`-6.71%..+3.94%`) | `1 / 6` | `0 kB` vs `10,240 kB` med (`100%`) | **`NEUTRAL / L3-ABSORBED`** |

### 3.3 Physical Interpretation (Cross-Locking `EXP-Q30a` / `W14-OBS-2`)

1. **Why AVX-512 VNNI Wins Decisively (`3.83x` 1T, `2.41x` 8T):** Because the entire `9.010 MiB` model resides in the `24 MiB` L3 cache, scalar decode is bottlenecked by nibble-unpacking and scalar integer MAC instructions rather than DRAM bandwidth (matching `Track S124`'s pure-$\mathbb{Q}$ roofline prediction). Fusing `vpopcntq` + `vpxorq 0x88` + `vpdpbusd` lifts single-core decode to `442.27 tok/s` (`542.09 tok/s` peak) and 8-thread decode to `766.91 tok/s` (`913.70 tok/s` peak — `5.68x` faster than `llm.asm`'s `134.94 tok/s`).
2. **Why `2 MiB` Huge Pages Are Honestly `NEUTRAL / L3-ABSORBED`:** Even when `8T` achieves `100%` (`10,240 kB / 10,240 kB`) genuine `2 MiB` PMD huge-page backing in `/proc/self/smaps`, the `9.010 MiB` working set (`~2,307` `4 KiB` pages) fits comfortably inside Tiger Lake's `1,536`-entry sTLB + `24 MiB` L3 cache, eliminating the DRAM-scale TLB thrashing that drives `llm.asm`'s `+10%` gain on a `1.06 GiB` model. Furthermore, unprivileged Linux `MADV_HUGEPAGE` compaction on a fragmented live host (`buddyinfo` `order-9 = 0`) exhibits stochastic `20%–100%` promotion unless root pre-reserves `vm.nr_hugepages`.

---

## 4. Verification & Reproducibility

- Pure-stdlib fail-closed verifier (`verify_s125_avx512_l3.py --check --json`) validates `holosphere_v3_avx512.c` SHA-256, `PREREG-W14` SHA-256, closed-form arena bytes, `[16,11,4]` SECDED (`16/16` SEC, `120/120` DED), `VPDPBUSD` `+8` bias identity, `CayleySU2` norm, `FWHT_256 x bent4` orthonormality, and every empirical A/A and interleaved triple statistic.
- Assertion-free R5 suite (`test_s125_avx512_l3_r5.py`) achieves `100.0%` mutation kill rate (`0` survived) under `aletheia mutate --guards require_ok --max-mutants 0`, passes 3-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and passes dual external `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`.
- All compiled test binaries are created strictly inside ephemeral temporary directories and deleted on exit (`ELF=0`, `PYC=0`, `WEIGHTS=0`).
