# SOP-27 Why-Peel: WD-CSD v5 Live RTX 3080 Regression (`v5` -> `v5.1`)

**Target:** `scratch/sprint_dec24/wd_csd_triton_decode/v5_gqa_union/GPU_BENCH_RESULTS_V5.json` (`42` live RTX 3080 `sm_86` arms, `0` certificate violations, `cuda_graph_bit_exact=true`, `EXIT_VRAM_MIB=1.0625`, `100.6 Hz` NVML).
**Surprise (`SOP-25`):** Mode B (`lo_mean`) pruned `98.3%` at `128K` and `screen` beat `v3` (`94–103 us` vs `97–106 us`), yet `gather_us` collapsed `10×–25×` (`5.8–51.1 GB/s`, `46.6–75.9 W` vs `v3` `301–360 GB/s`, `81–86 W`): `8K-B = 398.6 us (0.307×)`, `Dory L5 = 412.9 us (0.299× vs v3 92.8 us)`, `128K-B = 729.4 us (2.074×)`, `128K-A = 4103.1 us (0.369× vs v3 542.4 us)`.

---

## T1 — Implementation & Compiler Disassembly Sieve (PRIMARY CAUSE: `10×–25×` Gather Stall + `2.17×` Compact Regression)

Direct offline `sm_86` PTX (`ptxas -v`) and SASS (`nvdisasm`) disassembly of `_wd_csd_gather_union_v5_kernel` (`MODE=3`, `G=4`, `num_warps=8`, `num_stages=1`, `maxnreg=96`, runtime `div16` specialization) establishes the exact cycle-level mechanism:

1. **Software-Emulated `tl.dot(..., input_precision="ieee")` with 16-Way SMEM Bank Conflicts (`144 LDS.128 + 64 LDS.64` per `32`-token cluster):**
   - `input_precision="ieee"` disables Tensor Cores on `sm_86`; Triton lowered all three `16×16` `tl.dot` calls (`Q@K^T`, `P@V_lo`, `P@V_hi`) into shared-memory FP32 matmuls (`16,384 B` `smem`, `72 LDS.128 + 32 LDS.64 + 6 BAR.SYNC.DEFER_BLOCKING + 256 FFMA` inside inner loop `$L__BB0_4` per `16`-token micro-tile).
   - PTX lines `95–101` & `438–441`: `%r5 = %tid.x & 15` (`col_k`), `%r6 = %tid.x & 240` (`row_q * 16`), `%r26 = smem + (%r6 << 5) = smem + row_q * 512`, `%r27 = smem + (%r5 << 9) = smem + col_k * 512`. Because `512 B = 128 banks = 0 mod 32`, all `16` distinct columns in a warp hit the **exact same 4 banks** on every `ld.shared.v4.b32 [%r27 + 8192 + 16*k]` (`32×` per micro-tile) — an un-broadcastable **16-way SMEM bank conflict**.
   - Padding `G=4` (`G=3` Dory) to `M=16` forced warps `2..7` (`75%` of threads; `81.25%` on Dory) to execute the full bank-conflicted `LDS.128` storm on dummy zero rows, saturating `sm_86`'s single `128 B/cycle` SM-wide SMEM crossbar (`~16K–22K` SM cycles = **`~13.0–15.6 us` per `16`-token micro-tile** across every single arm!).
   - `num_warps=8`, `maxnreg=96`, `smem=16 KB`, `num_stages=1` capped occupancy at `2 CTAs/SM` (`96` CTAs chip-wide vs `v3`'s `5 CTAs/SM` = `240` CTAs) with zero global-load latency hiding.
2. **Verified Disproof of Two Source-Level Suspects:** Direct `$L__BB0_4` PTX/SASS inspection proved LLVM CSE already merged `vp_lo`/`vp_hi` into a single `LDG.E` (`ld.global.b32`) and LLVM LICM already hoisted `Q`/`Mu` out of `$L__BB0_4` (`0` `Q`/`Mu` loads inside the loop). `v5.1` nevertheless makes single `V` load and hoisted `Q`/`Mu` explicit in source + enforced by AST and PTX inner-loop gates.
3. **`compact_union_v5` 8-CTA Underutilization:** `grid=(B*Hkv=8,)` left `40/48` SMs (`83%`) idle while scanning `G=4` heads serially, regressing `128K` `compact_us` from `18.4–20.5 us` (`v3`) to `39.9 us` (`v5`).
4. **`screen_split_v5` `8K` Wave Imbalance & Inner-Loop `MUFU.SQRT`:** `S_SCR=8` at `8K` (`C=256`, `b_hkv=8`) launched `64` CTAs (`1.33` waves on `48` SMs), and `norm = sqrt(sum(q*q))` + `q_l1` were recomputed inside the `C`-tile loop (`4 MUFU.SQRT`, `46 BAR.SYNC`).

---

## T2 — Workload, Skew & Split-Granularity Sieve (SECONDARY AMPLIFIERS)

1. **GQA-Union Straggler Inflation:** Forming the `G=4` head union inflated `128K` Mode A straggler depth from `aMax=3,036` (`per=48` in `v3`) to `uMax=3,410` (`per=54`, `+12.5%` tail) and `32K` Mode A from `719` to `871` (`+21%` tail), while `128K` Mode B had only `1.01×` union reuse (`G*p=6.7%`, `p_U=6.6%`).
2. **`8K` / `Dory L5` `CHUNK_C=16` Tail Granularity:** With `aMax=179..256`, `CHUNK_C=16` spawned only `12–16` splits (`16` clusters/CTA); `CHUNK_C=8` for `C <= 512` halves `8K` split depth (`8` clusters/CTA).

---

## T3 — Architectural & Memory-Hierarchy Sieve (WHY `v5.1` RECOVERS FULL ROOF-LINE)

On `sm_86`, explicit register-level `G=3..4` union without `tl.dot` requires `128–158` regs (`2–3 CTAs/SM`) and `48–81` `BAR.SYNC`s. In contrast, `v3` already proved that **X-major per-head `grid=(B*Hq, MAX_SPLITS)` co-schedules all `G` sibling heads of each KV head back-to-back onto the RTX 3080's `4 MB` L2 cache**, achieving **`360.3 GB/s` logical BW (`93.8%` of 384 GB/s DRAM peak) at `128K` and `305.6 GB/s` on `Dory L5` (`1.51×` L2 sharing)**.

`WD-CSD v5.1` (`v5_1_gqa_union/`) therefore pairs X-major L2-co-scheduled adaptive split-K with:
- **Zero-`tl.dot` vectorized `gather_v5_1` (`4w/2stg`, `<=96r`, `0` spills, `0` `ld.global.b8`, `LDG.E.128` + `1× LDG.E.64` split-half `INT4-V`, `512 B` `smem` (`32×` smaller), `4 LDS.128` (`36×` fewer, 0 conflicts), `12` inner-loop `BAR.SYNC`, `5 CTAs/SM` = `240` CTAs chip-wide, full-`BC` `s_tile = c_tile`)**.
- **`32`-CTA `PACK=512` `compact_v5_1`** (`40` regs, `LDG.E.128`, `4×` parallelism -> `~12–16 us`).
- **Hoisted-norm `screen_split_v5_1`** (`46 -> 30` inner-loop `BAR.SYNC`, `0` inner-loop `MUFU.SQRT`, `78` regs) + exact `1.00`-wave `8K` `S_SCR=6` (`48` CTAs) + adaptive `chunk_c=8` for `C<=512`.
- **Preserved `v5` wins:** Mode B `lo_mean` (`98.3%` pruning @ `128K`), Split-Half `INT4-V`, `BoundDecodeV5_1` CUDA Graphs, MAC seals, `0` violations, plus all 6 R1 minor notes fixed.

---

## T4 — Roofline & Hardware Bedrock Sieve (NON-NEGOTIABLE BOUNDS)

- **RTX 3080 DRAM ceiling (`384 GB/s`):** At `128K` Mode B (`13.6 MB` logical `int8k_int4v`), pure gather DRAM floor is `35.4 us`; with `screen ~95 us` (metadata read `256 KB × 8` + `UB` write) + `compact ~14 us` + `reduce ~10 us`, the hardware floor is **`~155–185 us` (`8.2×–9.7×` vs Flash `1512.4 us`)**.
- **At `128K` Mode A (`96.1 MB` logical / `83.6 MB` unique):** gather DRAM floor is `218–250 us` (realizable `~270–305 us` at `320–350 GB/s`), giving **`~390–425 us` (`3.55×–3.88×` vs Flash, beating `v3` `542.4 us` by `~1.3×`)**.
- **At `Dory L5 8K` (`G=3`, `13.3 MB` logical / `8.8 MB` unique):** gather floor is `23–35 us` (realizable `~42–50 us`), giving **`~81–89 us` (`1.39×–1.53×` vs Flash `123.6 us`, beating `v3` `92.8 us`)**.
- **Permanent PTX/AST/Roofline Regression Guard (`v5.1`):** Phase A compiles ALL 5 live `N ∈ {8K..128K}` and fail-closes if `smem > 1024 B (BC=32)`, `ld.shared > 24`, `loop_lds > 14`, `bar.sync > 25`, `ld.global.b8 > 0`, `spills > 0`, or `tl.dot` reappears; live bench logs `gather_eff_gbs` & `gather_bw_ratio_vs_flash` per arm.
