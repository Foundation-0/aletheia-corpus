# Ready-to-Post Technical Reply for `Moissanite-Labs/siliquant#23` & `#25`

---

## Reply for `Moissanite-Labs/siliquant#23` (Directly Addressing `@mithrax-exo`'s 12:48Z Comment)

@mithrax-exo — thank you for those three concrete numbers from `#12`. They sharpened the exact two engineering questions that matter before any serving plan: **(a) can intra-block serial decoding be broken without losing spherical shaping gain**, and **(b) can `E_8` actually have a compact, fast packed file codec?**

We just completed an exact pure-$\mathbb{Z}/\mathbb{Q}$ proof and a clean-room C11 microbenchmark directly against PR `#12` (`shape/ballpack.c @ 20d13d5`), opened as Draft PR https://github.com/Moissanite-Labs/siliquant/pull/35:

### 1. Breaking the 32-step intra-block chain (`0.00%` shaping loss, `0` hardware divisions)
- **Algorithm:** Replacing the 32-step sequential coordinate loop with an exact **binary-tree shell-convolution bijection** (`32 -> 16 -> 8 -> 4 -> 2 -> L1 LUT`) splits each ball/shell node at the midpoint via $S_n(r) = \sum_{a=0}^r S_{n/2}(a)\,S_{n/2}(r-a)$ and $W_n(B) = \sum_{a=0}^B S_{n/2}(a)\,W_{n/2}(B-a)$.
- **Zero rate/shaping penalty:** Exact codebook size is preserved (`W_32(783) = 86775110168433561078044359892823273950209`, **`0.00%` energy penalty** — whereas naively splitting into independent `16D`/`8D`/`4D` balls costs `+4.51%` / `+10.40%` / `+17.72%` average squared energy at `136` bits).
- **Depth & table collapse:** Critical-path depth drops **`32 -> 4`** (`8×`), compact table size drops **`8.77×`** (`620,928` B -> **`70,780` B**), and every split uses universally certified Granlund-Montgomery / Barrett multiply-shift reciprocals (`objdump -d` confirms **`0` hardware `div`/`idiv` instructions** across all 6 hot unrankers under `gcc -O3 -march=native`, `gcc -O3`, and `clang -O3`).

### 2. First working packed binary C11 `E_8^4` codec (closing *"every E8 arm are counted bits with no file"*)
- Using the reduced squared norm $m = \|y\|^2 / 2 \in \mathbb{Z}_{\ge 0}$, an outer `E_8^4 -> E_8^2 -> E_8` tree (depth **`2`** to 4 independent `E_8` blocks!) plus an inner `8 -> 4 -> 2` parity-tracked LUT collapses `BallIndex`'s `E_8` DP table from **`11.19 MB` -> `56,850` B (`196.8×` smaller)** at `136`b (`4.500` bpw, `m_max = 391`) and **`1.38 MB` -> `5,490` B (`250.8×` smaller, L1d-resident!)** at `88`b (`3.000` bpw, `m_max = 48`).
- Verified **`0 / 100,000` mismatches** (`3.2M` weights, `400,000` $E_8$ sub-blocks each) on both `136`b and `88`b, plus **`0 / 100,000` set-membership mismatches** on `Z^32 (136b)` against `ballpack.c:zb_rank/zb_unrank`.

### 3. Honest empirical throughput & verdict on `#23`'s `Q4_K_M` CPU falsifier
Measured over `100,000` full-width blocks (`3.2M` weights/trial) × `7` trials on an `AMD Athlon Silver 3050U` (`GCC 16.2.1` / `Clang 23.1.3`, preemption-free `CLOCK_THREAD_CPUTIME_ID` per-core throughput, `CV 0.4%–3.3%`, `range 1.0%–7.8%`; full `CLOCK_MONOTONIC` 1t/2t logs in `c-bench/bench_results.json`):

| Codec / Kernel | Compact Table | `gcc -O3 -march=native` | `gcc -O3` | `clang -O3` | vs. `Q4_K_M` (`45,000 M w/s/c`) |
|---|---:|---:|---:|---:|---:|
| Baseline `ballpack.c` (`Z^32` 136b) | `620.9 KB` | `20.86 M w/s/c` (`1.00×`) | `19.72 M w/s/c` | `27.29 M w/s/c` | `1,649×`–`2,282×` slower |
| `ztree_fast` (`Z^32` 136b) | `70.8 KB` (+ ckpt) | **`46.32 M w/s/c` (`2.22×`)** | **`47.18` (`2.39×`)** | `36.49` (`1.34×`) | **`954×`–`1,233×` slower** |
| `e8tree_fast_batch4` (`E_8^4` 136b) | `56.9 KB` (+ ckpt) | **`37.21 M w/s/c` (`1.78×`)** | **`37.67` (`1.91×`)** | **`32.65` (`1.20×`)** | **`1,195×`–`1,378×` slower** |
| `e8tree_compact` (`E_8^4` 88b) | **`5.49 KB` (L1d)** | **`58.04 M w/s/c` (`2.78×`)** | **`59.02` (`2.99×`)** | **`65.33` (`2.39×`)** | **`689×`–`775×` slower** |

**Honest conclusion:** Your baseline measurement (`20–25 M w/s/c`) reproduces cleanly (`19.7–27.3 M w/s/c`), and **your CPU falsifier stands**: even with `0` divisions, depth `2–4`, and L1d-resident `5.49 KB` tables, **scalar CPU enumerative unranking is still `689×`–`1,233×` slower than `Q4_K_M`**. So on a CPU, `PZ32` / `E_8^4` will not beat `Q4_K_M` on serving tokens/sec. Where this changes the plan for `#23` & `#25` is:
1. **`#23` now has a real, tested C11 file codec for `E_8^4`** (at both `4.500` and `3.000` bpw) that is already `1.8×`–`3.0×` faster than `Z^32` `ballpack.c` on CPU.
2. **For HBM-bound GPU/TPU serving (`#25` Step 2–3),** eliminating the 32-step serial chain, eliminating all hardware divisions, and shrinking tables from `620.9 KB` / `11.19 MB` to SRAM-resident `5.5–70.8 KB` removes the two hard blockers to warp-parallel SIMT (`32` blocks/warp) or Pallas VREG vectorized dequantization.

---

## Companion Note for `Moissanite-Labs/siliquant#25` (Directly Addressing `@mithrax-exo`'s 16:52Z Format-Match Comment)

@mithrax-exo — your `16:52Z` Voronoi-vs-Ball comparison (`VE832:16` `0.0551` and `VE8Z32:16` `0.0434` losing to `Q4_K_M` `0.0333`, while **`EBG32:b136s8` scores `0.0208` KL on Qwen2.5**, `1.60×` under `Q4_K_M`) nails the core discipline issue for the proof chain: **Step 1 quality and Step 2 decode speed MUST be measured on the exact same codebook.**

Three concrete points directly answering your `16:52Z` note, backed by Draft PR https://github.com/Moissanite-Labs/siliquant/pull/35 (`0` warnings under GCC 16 / Clang 23, `0` hardware `div`/`idiv` instructions in `objdump -d`, `0 / 300,000` mismatches across `Z^32 136b`, `E_8^4 136b`, and `E_8^4 88b`):

1. **Step 1 & Step 2 Now Match 1-to-1 on `EBG32:b136s8` (`0.0208` KL on Qwen2.5):**
   - Our new pure-C11 `ballpack_tree.c` codec is **NOT** a Voronoi decoder — it is a verified, zero-division packed binary file encoder & decoder for **`EBG32:b136s8` itself** (`E_8^4` in one ball per 32 weights, `136` bits + `8`-bit scale = `4.500` bpw, `m_max = 391`, `W = 85889107931845736051215402649708868585601`), plus `EBG32:b88s8` (`3.000` bpw, `m_max = 48`).
   - Instead of PR `#12` `BallIndex`'s 32-step serial DP loop (`11.19 MB` table at `136`b), our reduced-norm binary tree (`E_8^4 -> E_8^2 -> E_8`, depth **`2`** to 4 independent `E_8` blocks) + inner `8 -> 4 -> 2` LUT shrinks the compact table **`196.8×`** (`56.9 KB` at `136`b; **`5.49 KB` L1d-resident** at `88`b) and decodes **`32.65–37.67 M w/s/c` (`136`b, `1.20×–1.91×` vs. `ballpack.c`)** and **`58.04–65.33 M w/s/c` (`88`b, `2.39×–2.99×`)** across GCC/Clang single-thread (`1t`) runs on a single Zen-1 core! Because `E_8_Had` (`#24`) is an orthogonal rotation of `E_8`, the exact same `EBG32:b136s8` binary packing layer applies directly to `E_8_Had` in a ball (fusing the orthogonal $H_8/\sqrt{8}$ at GEMV/dequant time).
2. **Honest Clarification on `#24`'s `4.47` bpw Encoding (`siliquant_leech_shaping_r2.py:1048-1192`):**
   - Checking `#24`'s Part C code directly: the `4.46875` bpw (`~4.47` bpw) `E8_Had_certified_split_hessian` arm is **NOT** a Voronoi code — it uses **8D ball-cut quantization** (`_quantize_matrix_8d_ball`, `28` bits per 8D `E_8_Had` block = `3.50` bpw) applied **only to the `60/64` non-outlier columns** (`60/64 × 3.50 = 3.28125` bpw) with one bisected no-clip scale per `128` weights (`+16/128 = 0.125` bpw), plus `4/64` outlier columns kept in FP16 (`+1.000` bpw) and a `64`-bit dense column bitmap (`+0.0625` bpw, summing cleanly to `3.28125 + 0.125 + 1.000 + 0.0625 = 4.46875` bpw as documented in `#24`'s `README.md:68,75`, while `siliquant_leech_shaping_r2.py:1190` computes `4.398438` in-place), counted bits with no packed file yet (and only scored on synthetic matrices so far). So your insight stands: no Voronoi arm has beaten `Q4_K_M` on real weights, and `VH8Z32:16` in your queued 15-row run will cleanly test whether turning helps the fast Voronoi format.
3. **Honest Roofline Boundary for Step 3:**
   - Even with depth `2` (`E_8^4`) and `0` hardware divisions, scalar CPU unranking of `EBG32:b136s8` (`32.65–37.67 M w/s/c`, `26.5–30.6 ns/weight`) remains **`1,195×`–`1,378×` slower than `Q4_K_M` on CPU**, confirming `#23`'s falsifier on CPU. The concrete Step 2 path for `EBG32:b136s8` (`0.0208` KL!) is horizontal SIMD / GPU-warp / Pallas vectorization across `8`–`32` blocks using these SRAM-resident `5.49 KB` / `56.9 KB` zero-division tables.
