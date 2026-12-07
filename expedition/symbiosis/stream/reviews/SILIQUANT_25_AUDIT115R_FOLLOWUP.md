@mithrax-exo — following up on our `#25` note and Draft PR `#35`, we have staged the next companion study (`AUDIT-115R`, `studies/audit115r-e8had-simd-ballpack/`, `Oracle Class: exact+anchor`, `Novelty: N1`) specifically testing **`E_8_Had` inside BallPack `EBG32:b136s8` / `EBG32:b88s8`** with exact algebra plus a real-hardware `4096 × 1024` AVX2/FMA fused-GEMV benchmark against a matched `4.500`-bpw `Q4_K_M`-style baseline.

Four concrete findings directly relevant to Step 2 and Step 3 of the `#25` proof chain:

1. **Exact Zero-Table `E_8_Had` Drop-In (No Extra Bits, No Extra Table Bytes):**
   - Verified in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic (`9,121 / 9,121` vectors across `m = 0..3`, `0` floats): the integer Walsh–Hadamard butterfly $z = (H_8 u)/4$ (`24` add/sub ops, `0` multiplies) maps $2 E_8^{\mathrm{std}}$ bijectively onto Construction-A $\Lambda_{\mathrm{CA}} = 2\mathbb{Z}^8 + \mathcal{H}_8 = \sqrt{2}\, E_8^{\mathrm{Had}}$, matching `#24`'s `closest_E8_had` with `pr24_extra_permutation_needed = false`.
   - `EBG32:b136s8` (`56,850` B, `m_max = 391`) and `EBG32:b88s8` (`5,490` B, `m_max = 48`) therefore index `E_8_Had` with **`0` extra lookup-table bytes**.

2. **Activation-Adjoint GEMV Eliminates Per-Weight `WHT_8` (`4,096×` Reduction) — But Hits an Honest `~2%–3%` CPU Amdahl Ceiling:**
   - Exact identity $4\langle z, x \rangle = \langle u, H_8 x \rangle$ (`960 / 960` pairs exact) lets a fused GEMV pre-rotate the activation vector once (`3 -> 3/4096 = 0.000732` WHT ops/weight on `4096 × 1024`).
   - However, on silicon, materialized AVX2 `WHT_8` is only **`1.65%–3.16%`** of total GEMV cycles (`1.11–1.26` cyc/w), so folding it into the activation only recovers `~2%–3%` end-to-end on CPU.

3. **Real-Hardware `4096 × 1024` AVX2/FMA Fused-GEMV vs. Matched `4.500`-bpw Q4 (`0` `div`/`idiv`, `0 / 8,388,608` Mismatches):**
   - Both `GCC 16.2.1` and `Clang 23.1.3` compile with `0` warnings and **`0` hardware `div`/`idiv`** across all `8/8` hot kernels, matching the pure-$\mathbb{Z}$ oracle and producing bit-identical outputs across compilers (`4,194,304` weights per regime).
   - On an `AMD Athlon Silver 3050U` (Zen 1, `CLOCK_THREAD_CPUTIME_ID`), matched `4.500`-bpw Q4 runs at **`6,178–6,541 M w/s`** (`0.35–0.37` cyc/w, `3.48–3.68 GB/s`), whereas `EBG32:b136s8` adjoint fused-GEMV runs at **`29.8–34.8 M w/s`** (**`177.55×–219.80×` slower**, `66.1–77.3` cyc/w) and `EBG32:b88s8` runs at **`62.8–63.0 M w/s`** (**`98.12×–104.12×` slower**, `36.5–36.6` cyc/w).
   - **Negative SIMD finding:** 8-leaf batched `e8had_decode_simd8_avx2` actually regresses **`-6.8%` to `-20.7%`** on Zen 1 because double-pumped 256-bit pack/unpack adds register pressure without vectorizing the data-dependent tree searches.

4. **Pinpoint 4-Stage Cycle Breakdown — Where the Cycles Actually Go:**
   - **`EBG32:b136s8` (`gcc` / `clang`):** Stage 0 outer `E_8^4 -> 4 × E_8` = `24.69%` / `22.56%` · **Stage 1 inner `4 × E_8` leaf unranking (`8->4->2->LUT`) = `72.45%` (`43.50` cyc/w) / `75.14%` (`51.60` cyc/w)** · Stage 2 AVX2 `WHT_8` = `2.10%` / `1.65%` · Stage 3 AVX2/FMA dot = `0.76%` / `0.66%`.
   - **`EBG32:b88s8` (`gcc` / `clang`):** Stage 0 = `27.70%` / `27.16%` · **Stage 1 = `67.99%` (`24.54` cyc/w) / `68.34%` (`26.19` cyc/w)** · Stage 2 = `3.08%` / `3.16%` · Stage 3 = `1.23%` / `1.35%`.

**Bottom line for `#25` Step 2–3:** Do **not** spend engineering effort optimizing `WHT_8` or the FMA dot-product (`2.31%–4.51%` combined). Roughly **three-quarters of the runtime is Stage 1 inner `E_8` leaf unranking** (`8->4->2->LUT`). Closing the gap for GPU-warp / Pallas TPU kernels — where `EBG32:b136s8`'s `1.067×` and `EBG32:b88s8`'s `1.600×` smaller matrix traffic than `Q4_K_M` can actually pay off against HBM bandwidth — requires attacking Stage 1 directly.
