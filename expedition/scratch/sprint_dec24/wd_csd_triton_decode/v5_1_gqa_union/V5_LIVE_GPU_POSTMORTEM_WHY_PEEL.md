# WD-CSD v5 Live RTX 3080 Postmortem & SOP-27 Why-Peel (`v5` -> `v5.1`)

## 1. Executive Summary (SOP-25 Telemetry Audit)

`WD-CSD v5` (`v5_gqa_union/GPU_BENCH_RESULTS_V5.json`) passed Round-1 blinded pre-GPU audit and completed all **42 live RTX 3080 (`sm_86`, 48 SMs, 384 GB/s) arms** with **0 certificate violations** across all 5 fail-closed counters (`score`, `mass`, `stored_kept`, `end_to_end`, `apriori`), **`cuda_graph_bit_exact=true`**, **`EXIT_VRAM_MIB=1.0625`**, and **`100.6 Hz` NVML (`0` failed reads, `1.000` hit rate)**.

Two core `v5` innovations succeeded cleanly on real hardware:
- **Mode B (`lo_mean`) certified anchor:** pruned **98.3%** of clusters at `128K` (`head_active=1.7%`, `union_active=6.6%`, `uMax=921`, `0` violations) and **95.1%** at `8K` (`head_active=4.9%`, `uMax=179`).
- **Stage-1a `screen_split_v5` at `128K`:** `94.2–103.4 us` beat `v3` (`97.3–106.5 us`), and CUDA Graph capture cut host-launch bubbles by `10–65 us`.

However, **Stage-2 `_wd_csd_gather_union_v5_kernel` suffered a catastrophic `10×–25×` stall (`5.8–51.1 GB/s`, `46.6–75.9 W` vs `v3`'s `301–360 GB/s`, `81–86 W`)**, causing `v5` to lose badly to `v3` on every single arm:

| Workload (`BC=32`, `D=128`) | Flash (`us`) | `v3` `int8` (`us` / `×`) | `v5` `int8k_int4v` (`us` / `×`) | `v5` `scr/cmp/gth/red` (`us`) | `v5` `gather` BW (`GB/s`) | `v5` `us / 16-tok subtile` |
|---|---:|---:|---:|---|---:|---:|
| `synth 8K` Mode A | `122.5` | `90.9` (`1.359×`) | `422.3` (`0.290×`) | `94.2 / 49.2 / 451.5 / 6.1` | `15.6` | `14.11` |
| `synth 8K` Mode B | `122.5` | — | `398.6` (`0.307×`) | `36.9 / 30.7 / 409.6 / 6.1` | `5.8` | `13.65` |
| `Dory L5 8K` (`G=3`) | `123.6` | `92.8` (`1.334×`) | `412.9` (`0.299×`) | `36.9 / 30.7 / 428.0 / 6.1` | `20.5` | `13.38` |
| `synth 32K` Mode B | `398.7` | `160.7` (`2.459×`, A) | `425.4` (`0.937×`) | `50.2 / 14.3 / 414.6 / 5.1` | `8.8` | `12.96` |
| `synth 128K` Mode A | `1512.4` | `542.4` (`2.782×`) | `4103.1` (`0.369×`) | `95.2 / 39.1 / 3974.1 / 13.3` | `21.0` | `36.80` (`~2.8` waves) |
| `synth 128K` Mode B | `1512.4` | — | `729.4` (`2.074×`) | `101.4 / 39.9 / 662.5 / 11.3` | `20.2` | `20.70` (`~1.6` waves) |

Notice the smoking-gun invariant: every single `1`-wave arm (`8K-A`, `8K-B`, `16K-B`, `32K-B`, `Dory L5`), regardless of whether it moved `2.4 MB` or `23.4 MB`, took a nearly constant **`~410–490 us` (`13.0–15.8 us` = `~22,000` cycles per single `16`-token micro-tile!)**, and `bf16` vs `int8_kv` vs `int8k_int4v` differed by only `8–12%` despite `2.67×` fewer bytes.

---

## 2. SOP-27 Why-Peel (Disassembly Proof from `ptxas -v` + `nvdisasm`)

### Root Cause #1 (T1 Implementation Bug — Primary `10×–25×` Killer): Software-Emulated `M=16` `tl.dot(..., input_precision="ieee")` with 16-Way SMEM Bank Conflicts & 75% Wasted Dummy Warps
Offline `sm_86` PTX & SASS (`nvdisasm`) disassembly of `_wd_csd_gather_union_v5_kernel` (`MODE=3`, `G=4`, `num_warps=8`, `num_stages=1`, `maxnreg=96`, `div16` runtime specialization) proves the exact cycle-level stall:
1. **`144 LDS.128` + `64 LDS.64` + `12 BAR.SYNC.DEFER_BLOCKING` per `32`-token cluster:** Because `input_precision="ieee"` disables Tensor Cores, Triton lowered all three `16×16` `tl.dot` calls (`Q@K^T`, `P@V_lo`, `P@V_hi`) into shared-memory-staged scalar FP32 matmuls (`16,384 B` `smem`, `72 LDS.128 + 32 LDS.64 + 6 BAR.SYNC + 256 FFMA` inside inner loop `$L__BB0_4` per `16`-token micro-tile).
2. **Hard 16-way shared-memory bank conflicts (`0 mod 32` banks):** In PTX lines `95–101` & `438–441`:
   - `%r5 = %tid.x & 15` (`col_k ∈ 0..15`), `%r6 = %tid.x & 240` (`row_q * 16`).
   - `%r26 = smem + (%r6 << 5) = smem + row_q * 512` and `%r27 = smem + (%r5 << 9) = smem + col_k * 512`.
   - A `512`-byte row stride equals `128` 4-byte SMEM banks (`0 mod 32`). Every `ld.shared.v4.b32 [%r27 + 8192 + 16*k]` (`32×` per micro-tile!) causes all `16` distinct columns in a warp to read different addresses mapping to the **exact same 4 banks** — an un-broadcastable **16-way bank conflict**!
3. **`75%–81.25%` wasted dummy warps fighting one SMEM crossbar:** Padding `G=4` (`G=3` on Dory) to `M=16` forced warps `2..7` (`75%` of all threads; `81.25%` on Dory) to execute the entire bank-conflicted `72 LDS.128 + 32 LDS.64` sequence on dummy zero rows, saturating `sm_86`'s single `128 B/cycle` SM-wide shared-memory crossbar (`~16K–22K` SM cycles = **`~13.5 us` per `16`-token micro-tile**).
4. **`2.5×` occupancy collapse + zero latency hiding:** `num_warps=8`, `maxnreg=96`, `smem=16 KB`, `num_stages=1` capped residency at `2` CTAs/SM (`96` CTAs chip-wide vs `v3`'s `5` CTAs/SM = `240` CTAs), while DRAM sat `>90%` idle (`46.6–75.9 W`).

### Verified Disproof of Two Preliminary Hypotheses (Honest PTX Forensic Check)
Direct inspection of `$L__BB0_4` PTX/SASS **disproved** two suspected bugs from static source inspection (`#8645`):
- **Double `V` load (`vp_lo`/`vp_hi`):** LLVM CSE **already merged** both loads into a single `@%p35 ld.global.b32` (`LDG.E`) in `$L__BB0_4`.
- **Loop-internal `Q`/`Mu` loads:** LLVM LICM **already hoisted** `Q` and `Mu` completely out of `$L__BB0_4` (`0` `Q`/`Mu` loads in the inner loop).
Nevertheless, `v5.1` makes single `V` load and hoisted `Q`/`Mu` **explicit in source AND enforced by static AST + PTX gates**, removing any dependence on fragile compiler passes.

### Secondary Bottlenecks (T1 + T2)
- **T1 (`compact_union_v5` 8-CTA underutilization):** Launching `grid=(B*Hkv=8,)` left `40/48` SMs (`83%`) idle while scanning `G=4` heads serially, regressing `128K` `compact_us` from `18.4–20.5 us` (`v3`) to `39.9 us` (`v5`).
- **T2 (GQA-union straggler tail amplification):** Taking the union across `G=4` heads inflated `128K` Mode A straggler depth from `aMax=3,036` (`per=48` in `v3`) to `uMax=3,410` (`per=54`, `+12.5%` tail), and `32K` Mode A from `719` to `871` (`+21%` tail), while `128K` Mode B had only `1.01×` union reuse (`G*p=6.7%` vs `p_U=6.6%`).
- **T1 (`8K` `screen` tail wave & inner-loop `MUFU.SQRT`):** At `8K` (`C=256`, `b_hkv=8`), `S_SCR=8` launched `64` CTAs (`1.33` waves on `48` SMs), and `screen_split_v5` recomputed `norm = sqrt(sum(q*q))` and `q_l1` inside the `C`-tile loop (`4 MUFU.SQRT` + `46 BAR.SYNC` per tile).
- **T2 (`8K` `CHUNK_C=16` split granularity):** At `8K` / `Dory L5` (`aMax=179..256`), `CHUNK_C=16` spawned only `12–16` splits (`16` clusters/CTA); `CHUNK_C=8` for `C <= 512` halves `8K` tail depth (`8` clusters/CTA).

---

## 3. T3/T4 Architectural Resolution (`WD-CSD v5.1`)

On `sm_86`, explicit register-level `G=3..4` GQA union without `tl.dot` requires `128–158` regs (`2–3` CTAs/SM) and `48–81` `BAR.SYNC`s (`G`-head loop reductions). By contrast, `v3` already proved that **X-major per-head `grid=(B*Hq, MAX_SPLITS)` co-schedules all `G` sibling heads of each KV head back-to-back onto the RTX 3080's `4 MB` L2 cache**, achieving **`360.3 GB/s` logical BW (`93.8%` of DRAM peak) at `128K` and `305.6 GB/s` on `Dory L5` (`1.51×` L2 sharing)**!

`WD-CSD v5.1` combines `v3`'s high-occupancy X-major L2-co-scheduled architecture with ALL proven `v5` wins:
1. **Zero-`tl.dot` Vectorized `gather_v5_1` (`4` warps, `2` stages, `<= 96` regs, `0` spills, `0` `ld.global.b8`):**
   - Uses `VEC_K = 16 if D == 128 else 8`, `VEC_V = 8` (`LDG.E.128` on `K` and `M0/1/2` `V`, `LDG.E.64` `1×` single load on split-half `INT4-V`), explicit hoisted `Q`/`Mu`, full-`BC` clusters (`s_tile = c_tile`, halving online-softmax rescaling depth!).
   - **`5` CTAs/SM (`240` CTAs chip-wide on `BC=32, D=128`), `smem = 512–1024 B` (`32×` smaller than `v5`), `4 LDS.128` (`36×` fewer than `v5`, ZERO bank conflicts!), `12–16` inner-loop `BAR.SYNC`!**
2. **Parallel `compact_v5_1` (`grid=(B*Hq,) = 32` CTAs, `PACK=512` for `C >= 512`):** `4×` more SMs active + `LDG.E.128`, `40` regs, `0` spills (`39.9 us -> ~12–16 us`).
3. **Hoisted `screen_split_v5_1` + exact `1.00`-wave `8K` `S_SCR=6` (`48` CTAs):** hoists `q_norm` & `q_l1` outside the `C` loop (`46 -> 30` inner-loop `BAR.SYNC`, `0` inner-loop `MUFU.SQRT`, `1059 -> 907` SASS insts, `78` regs).
4. **Adaptive `chunk_c` (`8` for `C <= 512`, `16` for `C > 512`)** + **Mode B `lo_mean` + Split-Half `INT4-V` + `BoundDecodeV5_1` CUDA Graphs + all 6 R1 minor notes resolved**.

### Verified `sm_86` PTX/SASS Before/After (`D=128`, `BC=32`, `MODE=3` `int8k_int4v`)

| Metric (per `32`-token cluster) | `v3` (`int8_kv`) | `v5` (`gather_union_v5`) | **`v5.1` (`gather_v5_1`)** | Improvement vs `v5` |
|---|---:|---:|---:|---:|
| `num_warps` / `num_stages` | `4 / 2` | `8 / 1` | **`4 / 2`** | `2×` latency hiding |
| Regs / thread (`spills`) | `95` (`0`) | `89` (`0`) | **`96` (`0`)** | `0` spills |
| Occupancy (`CTAs/SM` / chip-wide) | `5` / `240` | `2` / `96` | **`5` / `240`** | **`2.5×` occupancy** |
| Shared memory (`B`) | `128` | `16,384` | **`512`** | **`32×` smaller** |
| Scalar `ld.global.b8` | `64` | `0` | **`0`** | `0` scalar loads |
| Vectorized `LDG` (`K` + `V`) | `0` | `1× v2` + `1× b32` (×2) | **`2× LDG.E.128` + `2× LDG.E.64`** | **`100%` coalesced** |
| Inner-loop `LDS.128` / `LDS.64` | `4 / 0` | **`144 / 64` (16-way conflict!)** | **`4 / 0` (0 conflict)** | **`36×` fewer `LDS.128`** |
| Inner-loop `BAR.SYNC` | `8` | `12` (`8` warps) | **`12` (`4` warps)** | `0` dummy warps |
| `compact` CTAs (`B=1, Hq=32`) | `32` | `8` (`83%` SMs idle) | **`32` (`PACK=512`)** | **`4×` parallelism** |

### Roofline Projections for Live RTX 3080 (`v5.1` `int8k_int4v` CUDA Graph)
- **`128K` Mode B (`13.6 MB` logical, `aMax <= 921`):** `scr ~95` + `cmp ~14` + `gth ~48–62` + `red ~10` = **`~167–185 us` (`8.2×–9.0×` vs Flash `1512.4 us`)**.
- **`128K` Mode A (`96.1 MB` logical / `83.6 MB` unique, `aMax = 3036`):** `scr ~95` + `cmp ~14` + `gth ~270–305` + `red ~10` = **`~390–425 us` (`3.55×–3.88×` vs Flash; `1.3×` faster than `v3` `542.4 us`)**.
- **`Dory L5 8K` (`G=3`, `13.3 MB` logical / `8.8 MB` unique, `chunk_c=8`):** `scr ~24` + `cmp ~10` + `gth ~42–50` + `red ~5` = **`~81–89 us` (`1.39×–1.53×` vs Flash `123.6 us`, beating `v3` `92.8 us`)**.
- **`8K` Mode B (`2.5 MB` logical, `chunk_c=8`):** `scr ~24` + `cmp ~10` + `gth ~20–28` + `red ~5` = **`~59–67 us` (`1.83×–2.08×` vs Flash `122.5 us`, beating `v3` `90.9 us`)**.
