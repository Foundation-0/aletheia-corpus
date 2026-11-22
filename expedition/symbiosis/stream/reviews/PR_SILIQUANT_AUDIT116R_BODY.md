## Summary

Adds a strictly add-only, self-contained verification study (`studies/audit116r-e8-leaf-stage1-attack/`) attacking the **`68%–75%` Stage-1 inner `E_8` leaf unranking bottleneck** isolated by Draft PR **#36** (`AUDIT-115R`) on the `Moissanite-Labs/siliquant#25` proof chain (extending Draft PR **#35**, `AUDIT-112R`, and bridging **#23** & **#24`):

1. **Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Proofs (`e8_stage1_oracle.py`, `e8_stage1_audit.py`):** Proves with zero floats exact narrow integer widths (`uint32_t` on `88b`, pure `uint64_t` with zero `uint128_t` on `136b`, `uint16_t` `c4`, `uint8_t` `c2`), the `O(1)` top-bit CDF-prefix bucket guide (`b = rem >> sh`), exact concentration-of-measure uniform low-shell LUT hit bounds (`0.0010%` on `136b`), and the sharp **`516.58×` `D_8^+` leader-orbit phase transition** (`2,000 -> 1,033,160` leaders from `88b` to `136b`).
2. **Head-to-Head Real-Hardware C11 + AVX2/FMA Silicon Benchmark (`c-bench/`):** Benchmarks 6 Stage-1 variants (`baseline`, `(A) guide_a`, `(B) eytz_lut2`, `(B) eytz_lut3`, `(C1) d8_compact`, `(C2) d8_pshufb`) across 3 realistic weight distributions (`Uniform`, `Isotropic Gaussian`, `3% 6× Outlier Gaussian`) and a matched `4.500`-bpw `Q4_K_M`-style AVX2/FMA baseline over `4096 × 1024` (`8,388,608` decoded weights total) under both `GCC 16.2.1` and `Clang 23.1.3`.

- **Oracle Class:** `exact+anchor` (pure-$\mathbb{Z}/\mathbb{Q}$ exact algebraic oracle + real-hardware x86-64 AVX2/FMA empirical anchor)
- **Novelty:** `N1` (exact width, `O(1)` bucket guide, low-shell concentration bound, and `D_8^+` phase-transition proofs paired with dual-compiler 6-variant silicon benchmarking and an honest x86-64 CPU floor verdict)

---

## Core Verified Results

### 1. Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Receipts (Zero Floats, Zero Bare `assert`s)
- **Exact Narrow Widths:**
  - `EBG32:b88s8` (`m_max = 48`): $\max S_1 = 31,456,320$ (`25` bits at `m = 48`), $W_1(48) = 360,605,761$ (`29` bits $\implies$ **pure `uint32_t`**), $\max c_4 = 1,872$ (`uint16_t`), $\max c_2 = 16$ (`uint8_t`).
  - `EBG32:b136s8` (`m_max = 391`): $\max S_1 = 16,749,815,040$ (`34` bits at `m = 390`), $W_1(391) = 1,525,056,448,801$ (`41` bits $\implies$ **pure `uint64_t`, zero `uint128_t`**), $\max c_4 = 14,976$ (`uint16_t`), $\max c_2 = 24$ (`uint8_t`).
- **`O(1)` Top-Bit Bucket Guide (`b = rem >> sh`):** `guide_cdf[b] <= b << sh` proved exact on all `49/49` `88b` shells; expected extra sequential steps **`0.6116`** (`88b m=12 B=32`, max span `4`), **`4.3596`** (`136b m=97 B=32`, max span `26`), **`1.9711`** (`136b m=97 B=64`, max span `18`).
- **Concentration-of-Measure Falsification of Low-Shell LUTs:** Exact uniform $E_8^4$ ball hits for `m <= 2` (`19,208` B) / `m <= 3` (`72,968` B) are only **`0.000270%` / `0.001001%`** on `136b` (`0.756558%` / `2.341009%` on `88b`). Under per-block-scaled isotropic Gaussian weights (`524,288` leaves), `136b` records **`0 / 524,288` (`0.0000%`)** hits for BOTH `m <= 2` and `m <= 3` (`0.2075%` even with `3%` `6×` outliers; `88b`: `2.78%` isotropic / `14.40%` outliers).
- **`D_8^+` Leader-Orbit Phase Transition ($\Theta(m_{\max}^{7/2})$):** Exhaustive `m = 0..3` bijection verified across **`9,121 / 9,121`** vectors (`22` shapes = `95,503` perms = `764,024` B `pshufb`; `502` B binomial-mask table). Leaders jump **`516.58×`** from **`2,000`** (`88b`, `32,000` B L1d-resident) to **`1,033,160`** (`136b`, `16.53 MB` leader table / `19.41 MB` total, `4.85×` larger than `4 MiB` L3).

### 2. Real-Hardware C11 + AVX2/FMA Head-to-Head Results (`4096 × 1024`)
- **Compiler & Exactness Hygiene:** `0` warnings under `GCC 16.2.1` and `Clang 23.1.3` (`-O3 -march=native -Wall -Wextra -Werror -std=c11`); `objdump -d` proves **`0` hardware `div`/`idiv`** across all **`13/13` hot exported symbols**; `0` mismatches across **`8,388,608` decoded weights**; variants `0..3` match `AUDIT-115R` `z_output_sha256` bit-for-bit (`136b`: `4863b413...`; `88b`: `644aba45...`).
- **Measured Throughput (`AMD Athlon Silver 3050U`, Zen 1, `CLOCK_THREAD_CPUTIME_ID`, `5` trials + `1` warmup; matched `4.500`-bpw Q4 = `4,944.300` `gcc` / `4,595.687` `clang` M w/s/c):**

| Regime & Variant | Tables | Stage-1 Unif `gcc` / `clang` (cyc/w & speedup) | Stage-1 Gauss-Iso `gcc` / `clang` | GEMV `1t` `gcc` / `clang` (M w/s/c, speedup, vs Q4) |
| :--- | :---: | :---: | :---: | :---: |
| `88b` `baseline` | `5.5 KB` | `22.74` (`1.00×`) / `23.06` (`1.00×`) | `1.00×` / `1.00×` | `66.798` (`1.00×`, `74.02×`) / `62.277` (`1.00×`, `73.79×`) |
| **`88b` `(A) guide_a`** | **`93.5 KB`** | **`12.43` (`1.83×`) / `12.95` (`1.78×`)** | **`1.82×` / `1.82×`** | **`92.818` (`1.39×`, `53.27×`) / `87.093` (`1.40×`, `52.77×`)** |
| `88b` `(B) eytz_lut2` / `lut3` | `160–214 KB` | `1.02×`–`1.01×` / `1.06×`–`1.05×` | `1.03×`–`1.01×` / `1.09×`–`1.02×` | `0.97×`–`0.96×` / `1.01×`–`1.02×` |
| `88b` `(C1) d8_compact` | `42.8 KB` | `36.16` (`0.63×`) / `40.87` (`0.56×`) | — | `46.940` (`0.70×`) / `42.698` (`0.69×`) |
| `88b` `(C2) d8_pshufb` | `806 KB` | `13.30` (`1.71×`) / `12.83` (`1.80×`) | `1.69×` / `1.67×` | `90.749` (`1.36×`, `54.48×`) / `81.262` (`1.30×`, `56.55×`) |
| `136b` `baseline` | `686 KB` | `41.21` (`1.00×`) / `49.52` (`1.00×`) | `1.00×` / `1.00×` | `32.366` (`1.00×`, `152.76×`) / `33.208` (`1.00×`, `138.39×`) |
| **`136b` `(A) guide_a`** | **`1.60 MB`** | **`31.08` (`1.33×`) / `32.35` (`1.53×`)** | **`1.28×` / `1.72×`** | **`34.991` (`1.08×`, `141.30×`) / `38.226` (`1.15×`, `120.22×`)** |
| `136b` `(B) eytz_lut2` / `lut3` | `1.41–1.47 MB` | `0.77×`–`0.76×` / `0.95×`–`0.83×` | `0.77×`–`0.78×` / `0.95×`–`0.81×` | `0.89×`–`0.87×` / `0.94×`–`0.92×` |
| `136b` `(C1) d8_compact` | `18.65 MB` | `70.44` (`0.58×`) / `76.57` (`0.65×`) | — | `21.645` (`0.67×`) / `25.309` (`0.76×`) |
| `136b` `(C2) d8_pshufb` | `19.41 MB` | `36.38` (`1.13×`) / `29.43` (`1.68×`) | `1.29×` / `1.41×` | `33.539` (`1.04×`, `147.42×`) / `44.514` (`1.34×`, `103.24×`) |

- **Honest Verdict:** **`(A) guide_a`** is the clear drop-in winner (`1.83×` `88b` / `1.33×–1.72×` `136b` Stage-1 speedup, zero bitstream/encoder changes, `12.1×` smaller than `d8_pshufb` at `136b`). Yet x86-64 CPU GEMV still hits a hard scalar-ALU floor (**`~53×` `88b` / `~103×–141×` `136b` slower** than matched Q4), confirming practical deployment belongs on **HBM-bandwidth-bound GPUs/TPUs** where `guide_a`'s 1-shift `O(1)` lookup eliminates warp branch divergence.

---

## Verification & Hygiene

- Strictly add-only under `studies/audit116r-e8-leaf-stage1-attack/` (`9` files, `0` edits to existing repository files or `.github/`, `0` binaries, `0` `__pycache__`).
- **4-Mode `-I` Parity:** `-I -B`, `-I -O -B`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B` bit-identical (`093d8f4eb8f1ecf6...`, inner `55098d900544b0dd...`), `--check e8_stage1_certificate.json` returns `valid: true`; 3-mode `-I` C11 verify-only parity bit-identical (`ea0826ef4a817060...`).
- **Mutation & Audit Gates (`AUDIT-116R`):** **`40 / 40` (`100.0%`)** live `aletheia v2.0.0 mutate --max-mutants 0` KILLED (`27/27` `e8_stage1_audit.py` + `13/13` `e8_stage1_oracle.py`, `0` survived, `truncated=False`) + **`7 / 7` (`100.0%`)** `if`-guard AST `BoolOp` KILLED, `test_e8_stage1_r5.py` `3/3 OK` under `-I -O -B -W error`, and `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings).

Related: #25, #35, #36, #23, #24
