## Summary

Adds a strictly add-only, self-contained verification study (`studies/audit115r-e8had-simd-ballpack/`) answering the next two engineering questions on the `Moissanite-Labs/siliquant#25` proof chain (building directly on Draft PR **#35**, `AUDIT-112R`, and bridging **#23** & **#24`):

1. **Exact Pure-$\mathbb{Z}/\mathbb{Q}$ `E_8_Had` Zero-Table Isometry & Adjoint GEMV Proof (`e8had_isometry_oracle.py`, `e8had_isometry_audit.py`):** Proves with zero floats that BallPack's existing `E_8^4` tree-unranking tables index `E_8_Had` with **`0` extra lookup-table bytes** via the `0`-multiply integer Walsh–Hadamard butterfly $z = (H_8 u)/4$, and that pre-rotating the activation vector $x \mapsto H_8 x$ eliminates per-weight `WHT_8` inside fused GEMV (`4,096×` fewer WHT ops on `4096 × 1024`).
2. **Real-Hardware C11 + AVX2/FMA Fused-GEMV Audit & 4-Stage Cycle Breakdown (`c-bench/`):** Benchmarks `EBG32:b136s8` (`4.500` bpw) and `EBG32:b88s8` (`3.000` bpw) head-to-head against a matched `4.500`-bpw `Q4_K_M`-style AVX2/FMA GEMV over `4096 × 1024` (`4,194,304` weights = `131,072` blocks) under both `GCC 16.2.1` and `Clang 23.1.3`, establishing an honest CPU compute-bound verdict and isolating **Stage 1 inner `E_8` leaf unranking** as **`72.45%–75.14%`** (`136b`) / **`67.99%–68.34%`** (`88b`) of total cycles.

- **Oracle Class:** `exact+anchor` (pure-$\mathbb{Z}/\mathbb{Q}$ exact algebraic oracle + real-silicon x86-64 AVX2/FMA empirical anchor)
- **Novelty:** `N1` (exact algebraic-isometry + activation-adjoint GEMV theorem proof paired with first measured AVX2/FMA fused-GEMV, matched Q4 baseline, and 4-stage cycle breakdown for `E_8_Had` BallPack; no claim of CPU superiority over `Q4_K_M`)

---

## Core Verified Results

### 1. Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Proof (Zero Floats, Zero Bare `assert`s)
- **Zero-Table `E_8_Had` Bijection (`m = 0..3`):** $z = (H_8 u)/4$ (`24` add/sub ops, `0` multiplies, inverse $u = (H_8 z)/2$) maps $2 E_8^{\mathrm{std}}$ bijectively onto Construction-A $\Lambda_{\mathrm{CA}} = 2\mathbb{Z}^8 + \mathcal{H}_8 = \sqrt{2}\, E_8^{\mathrm{Had}}$, where $\mathcal{H}_8 = \mathrm{RM}(1,3)$ is the self-dual `[8,4,4]` extended Hamming code (`16` codewords: `{wt 0: 1, wt 4: 14, wt 8: 1}`, $d_{\min} = 4$). Verified across all **`9,121 / 9,121` vectors (`9,120` nonzero)** with exact norm isometry $\|z\|^2 = 4m = \|u\|^2/2$ and exact theta counts $240\,\sigma_3(m)$.
- **DP Table Bit-Invariance (`392` shells) & `#24` Correspondence:** Matches `#24`'s `closest_E8_had(x) = closest_E8_std(x @ U_H8) @ U_H8` with `pr24_extra_permutation_needed: false` and **`0` extra table bytes** over `EBG32:b136s8` (`m_max = 391`, `56,850` B) and `EBG32:b88s8` (`m_max = 48`, `5,490` B L1d-resident).
- **Activation-Adjoint GEMV Identity:** $4\langle z, x \rangle = \langle u, H_8 x \rangle$ holds identically across all **`960 / 960`** tested `(u, x)` pairs, cutting `WHT_8` ops/weight **`4,096×`** (`3 -> 3/4096 = 0.000732` on `4096 × 1024`).

### 2. Real-Hardware C11 + AVX2/FMA Exactness, Throughput & 4-Stage Breakdown (`4096 × 1024`)
- **Compiler & Machine-Code Hygiene:** `0` warnings under `GCC 16.2.1` and `Clang 23.1.3` (`-O3 -march=native -Wall -Wextra -Werror -std=c11`); `objdump -d` proves **`0` hardware `div`/`idiv`** across all **`8 / 8` hot symbols** under both compilers.
- **Full-Matrix Exactness (`8,388,608` decoded weights total):** `0` lattice mismatches across `4,194,304` weights per regime (`131,072` blocks, `524,288` `E_8` leaves), `wht_scalar_avx2_simd8_identical: true`, cross-compiler bit-identical `z_output_sha256` (`136b`: `4863b413...`; `88b`: `644aba45...`), `128 / 128` blocks bit-identical to the pure-$\mathbb{Z}$ Python oracle, and exact materialized/adjoint/batch4 GEMV agreement across all `4,096` rows.
- **Empirical Throughput (`AMD Athlon Silver 3050U`, Zen 1, `CLOCK_THREAD_CPUTIME_ID`, `5` trials + `1` warmup; full dual-clock + contention logs in `c-bench/simd_bench_results.json`):**

| Kernel (`1t` unless noted) | Bpw | `gcc_native` (`M w/s` / `cyc/w` / vs Q4) | `clang_native` (`M w/s` / `cyc/w` / vs Q4) |
| :--- | :---: | :---: | :---: |
| `q4km_style_gemv_avx2_1t` (matched baseline) | `4.500` | **`6,178.179`** / `0.37` / **`1.00×`** | **`6,540.509`** / `0.35` / **`1.00×`** |
| `e8had_136b_decode_wht_avx2_1t` | `4.500` | `37.692` / `61.02` / `163.91×` | `34.458` / `66.75` / `189.81×` |
| `e8had_136b_decode_simd8_avx2_1t` *(negative finding)* | `4.500` | `33.411` / `68.84` / `184.91×` | `32.105` / `71.64` / `203.73×` |
| `e8had_136b_gemv_materialized_avx2_1t` | `4.500` | `33.789` / `68.07` / `182.84×` | `31.219` / `73.67` / `209.50×` |
| `e8had_136b_gemv_adjoint_batch4_avx2_1t` | `4.500` | **`34.798`** / `66.10` / **`177.55×`** | **`29.756`** / `77.30` / **`219.80×`** |
| `e8had_88b_decode_wht_avx2_1t` | `3.000` | `66.864` / `34.40` / `92.40×` | `61.288` / `37.53` / `106.72×` |
| `e8had_88b_decode_simd8_avx2_1t` *(negative finding)* | `3.000` | `53.044` / `43.36` / `116.47×` | `57.799` / `39.79` / `113.16×` |
| `e8had_88b_gemv_adjoint_batch4_avx2_1t` | `3.000` | **`62.966`** / `36.53` / **`98.12×`** | **`62.818`** / `36.61` / **`104.12×`** |

- **4-Stage Cycle Breakdown (`CLOCK_THREAD_CPUTIME_ID`, nominal `2300 MHz`):**
  - **`EBG32:b136s8`:** Stage 0 outer tree `24.69%` (`gcc`) / `22.56%` (`clang`) · **Stage 1 inner `4 × E_8` leaf unranking `72.45%` (`43.50` cyc/w) / `75.14%` (`51.60` cyc/w)** · Stage 2 AVX2 `WHT_8` `2.10%` / `1.65%` · Stage 3 AVX2/FMA dot `0.76%` / `0.66%`.
  - **`EBG32:b88s8`:** Stage 0 outer tree `27.70%` / `27.16%` · **Stage 1 inner `4 × E_8` leaf unranking `67.99%` (`24.54` cyc/w) / `68.34%` (`26.19` cyc/w)** · Stage 2 AVX2 `WHT_8` `3.08%` / `3.16%` · Stage 3 AVX2/FMA dot `1.23%` / `1.35%`.
- **Honest CPU Verdict & Negative Disclosure:** On Zen-1 CPU, `EBG32` remains decisively compute-bound (`98.12×–219.80×` slower than matched Q4), `simd8_avx2` regresses `-6.8%` to `-20.7%`, and eliminating Stage-2 `WHT_8` hits a `~2%–3%` Amdahl ceiling because **Stage 1 (`68%–75%` of cycles)** dominates. Any practical speedup on CPU or HBM-bound GPU/TPU must redesign Stage 1 inner `E_8` leaf unranking.

---

## Verification & Hygiene

- Strictly add-only under `studies/audit115r-e8had-simd-ballpack/` (`9` files, `0` edits to existing repository files or `.github/`, `0` binaries, `0` `__pycache__`).
- **4-Mode `-I` Parity:** `-I -B`, `-I -O -B`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B` bit-identical (`3344fc066debe71c...`, inner `5b56e0cd950e292d...`), `--check e8had_isometry_certificate.json` returns `valid: true`; 3-mode `-I` C11 verify-only parity bit-identical (`4c91275e...`).
- **Mutation & Audit Gates:** **`41 / 41` (`100.0%`)** `aletheia v2.0.0 mutate --max-mutants 0` KILLED (`22/22` `e8had_isometry_oracle.py` + `19/19` `e8had_isometry_audit.py`, `0` survived, `truncated=False`), `test_e8had_isometry_r5.py` `3/3 OK` under `-I -O -B -W error`, and `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings).

Related: #25, #35, #23, #24
