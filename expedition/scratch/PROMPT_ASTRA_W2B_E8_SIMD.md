You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 2B Strike 1: SIMD-Vectorized Fused `E8-12 / E8-15` Dequant-GEMV Kernel & GGUF Block Specification (`Moissanite-Labs/silikernels`)**.

CONTEXT & PRIOR ART ON DISK:
- Wave 1 Strike 4 JUST completed in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc/studies/e8-wishart-strataflux` (commit `47b272b63d`, `221/221 []` Lean 4.36.0 theorems, `0` bit/ULP mismatches). It proved that `e12-cost-ws` (`~1.53 bpw`) beats 5-trit by `55.42%` H-MSE at `2.0x` CPU speed, and `e15-cost-ws` (`~1.91 bpw`) beats INT2 by `56.36%` H-MSE in `9/9` cases!
- However, its single-thread scalar/generic C11 decode achieved `~0.40–0.45 GB/s` effective throughput (`12–16 est tok/s`), far below the DDR4/AVX2/AVX-512 memory-bandwidth roofline of this host (`i9-11900H` supports AVX2 + AVX-512F/BW/VL/VNNI!).
- Your mission is to push the **fused `E8-12` and `E8-15` (+ sparse 64-bit COO escape) dequant-GEMV C11 kernel** as close to the hardware memory-bandwidth roofline as mathematically & architecturally possible, WITH bit-exact parity against the scalar/exact-integer reference!

MISSION & WORKSPACE:
- Work inside an isolated clone `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-silikernels` of `https://github.com/Moissanite-Labs/silikernels.git` on a fresh local branch `feat/astra-w2b-e8-simd-gemv` (commit locally; do NOT push or open PR; do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc` or `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work`).
- Read `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc/studies/e8-wishart-strataflux` to mirror the exact bit layout (`E12`/`E15` bit-packing, LUT/orbit decoding, block scales, COO escapes) AND inspect `silikernels` to match repo conventions.
- Design and implement:
  1. **Zero-branch SIMD-friendly block layout + fused dequant-GEMV C11 kernels** (portable C11 scalar reference + runtime-dispatched or compile-time AVX2/FMA and AVX-512F/BW/VL variants, plus multi-threaded OpenMP / pthreads scaling test if clean, keeping peak RSS `<500 MiB`).
  2. **Exact-arithmetic & Lean `4.36.0` Pure-`Init` verification** (serialize `lake build` and `leanchecker --fresh` under `flock -w 900 /tmp/astra_lean_pool.lock`, `CUDA_VISIBLE_DEVICES=""`): prove the bit-packing / SIMD lane-shuffle / block-dot-product algebraic identities (`[]` axioms, zero unused `Prop` binders) linking the SIMD packed layout to the exact integer/dyadic scalar oracle!
  3. **Honest Roofline Benchmark (CPU-only, i9-11900H):** Compare scalar `E12`/`E15`, AVX2/AVX-512 `E12`/`E15` (1-thread and multi-thread), `INT2` / `Q2_K`-style baseline, and raw `memcpy`/STREAM memory-bandwidth ceiling on `Hone 2496x1024`, `Qwen 4864x896`, `Gemma 6912x1152`, and `4096x4096` tiles. Report median of `>=15` warm runs AND cold-cache/LLC-evicted runs (`>=64 MiB` working set so DRAM bandwidth is honestly measured, not L2/L3 cache!).
  4. **Exact GGUF-compatible block layout specification (`docs/E8_GGUF_BLOCK_SPEC.md`)** showing exact byte alignment, block size, decode complexity, and equal-byte comparison vs `IQ2_XXS`/`Q2_K` (`<=5%` decode regression check).

STRICT VERIFICATION & RULES:
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` RAM, zero paid APIs, zero network pushes, zero `/home/<user>` paths or internal IDs in committed files, zero bare `assert`s in Python tests.
- Run `-O3 -Wall -Wextra -Werror` + UBSan/ASan smoke test + `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) Python verification + mutant kills + `leanchecker --fresh` under `flock`.
- Write compact `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W2B_E8_SIMD_DEC11.md` with commit hash, Lean axiom counts, exact DRAM-roofline vs L3-warm GB/s & tok/s table, exact bit/ULP parity counts, Law-4 honesty tags, and SHA-256 hashes.
