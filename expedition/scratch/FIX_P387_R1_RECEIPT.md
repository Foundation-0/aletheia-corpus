# R1 Remediation Receipt — `EXP-P387-BW16-HAD16` (`fix-p387-r1`)

- **Target:** `$HOME/Projects/expedition/studies/p387_bw16_had16/`
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R1.md` (`NEEDS-FIX`: `P0: 0 | P1: 5 | P2: 15`)
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, `0` multi-GB weight downloads, zero Claude models/tools)
- **Status:** **ALL `5/5` P1 + `15/15` P2 CLOSED** — ready for blinded R2 re-audit.

---

## 1. P1 Closure Matrix (`5 / 5` Closed)

| Finding | Exact Fix | Verification Evidence |
|---|---|---|
| **P1-1** | Replaced `23.338340 dB` with `23.337559 dB` in `REPORT.md` §4.1 callout (plus exact `out=0.005726`, `cos=0.997691`, `ww=0.219112`, and heavy-tail `23.346839 dB`, `out=0.042947`, `ww=0.225399`); added empirical `none == fwht16` check in `verify_bw16_had16.py`. | Programmatic `REPORT.md` <-> `results.json` cross-check (`25/25` exact metric checks + `8/8` SHA-256 checks PASS; zero stale R1 typos). |
| **P1-2** | Added fail-closed `run_cvp_verification_tests()` in `verify_bw16_had16.py` testing all 5 decoders (`D16`, `E8xE8`, `LambdaA_RM14`, `BW16_int`, `LambdaA_RM24`): `64` fixed-point checks/lattice (`±row`, pairwise sums, 16 random integer combos), `16` open Voronoi-ball perturbations (`0.45 d_min`), `256` continuous `float64` Gaussian membership checks, `16` translation-equivariance checks, `32` exact-$\mathbb{Q}$ basis-integrality proofs (`y B^{-1} ∈ Z^16`), **`180` exact-$\mathbb{Q}$ Fincke–Pohst global CVP optimality proofs** (`32` dyadic + `4` continuous `float64` per decoder), and `3` R5 negative controls (`16/16` `+2 e_0` split between `RM(1,4)` and `BW_16`, `5/5` suboptimal lattice shifts caught by Fincke–Pohst, `35/64` violations caught for broken parity-free `BW_16` decoder). | Executed on every run (`full` and `--selftest`); `cvp_verification.status == "PASS"` in `results.json`. |
| **P1-3** | Vendored exact Apache-2.0 upstream metadata receipt `vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json` (`41,624 B`, `sha256:6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` matching upstream `SHA256SUMS` at `Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet @ 895215b92f8aefd9a408dbe64ff3b4a6dbdc6a31`). Replaced hardcoded literals in `verify_bw16_had16.py` with fail-closed `O_NOFOLLOW` + SHA-256 + duplicate-key/finite-JSON parser (`_load_vendored_selenite_receipt()`), pinned `GeoRefine @ dde862b4e0d69da1a33f02e07cd6b8b6eda5421c` (`glc_uni_core.c` `GLC_RM14_MASKS` & `glc_uni_kernels.cu` `D_RM14_MASKS` SHAs), and phrased `0.0623 bpw` (`+209.4 MB`) honestly as *consistent with* `1/16 = 0.0625 bpw` (`0.0002 bpw` / `0.32%` residual within 4-decimal rounding, unquantized-tensor weighting, and entropy coding). | Verified exact `Fraction` diffs from vendored receipt in `results.json` (`exact_q_oracle.selenite_provenance`); `audit-check` `0` findings on vendored JSON. |
| **P1-4** | Pinned `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, `MKL_NUM_THREADS`, `NUMEXPR_NUM_THREADS`, `VECLIB_MAXIMUM_THREADS` to `"1"` before `import numpy as np` in `verify_bw16_had16.py` (when unset/empty) and chunked `measure_voronoi_nsm()` (`batch_size=2048`) + atomic `O_CREAT|O_EXCL|O_NOFOLLOW` `results.json` writes. | All 6 `3x -I` modes (`full` + `--selftest` under `-I -B`, `-I -O -B`, `-I -B -W error`) with all BLAS env vars explicitly unset (`env -u ...`) PASS at `57.12–65.25 MiB <= 100 MiB` (`7.64–11.81s`). |
| **P1-5** | Added exact-$\mathbb{Q}$ LLL reduction (`_lll_reduce_q` with verified unimodular `U`, `|det U| = 1`, `U B == B_lll`), exact Gram–Schmidt verification, and **exhaustive exact-$\mathbb{Q}$ Fincke–Pohst minimal-shell enumeration** (`_exact_fincke_pohst_min_shell`, zero floats) across ALL 7 lattices (`Z16` `153` nodes, `D16` `1,470`, `LambdaA_RM14` `564`, `E8xE8` `1,697`, `LambdaA_RM24` `7,721`, `BW16_int` `15,839`, `DualTower_4BW16star` `14,115`), plus an R5 negative control (stretched `2Z x Z^15` -> `tau = 30 != 32`). `d_min_sq` and `kissing_number` are derived directly from the exhaustive search and cross-checked against combinatorial RM formulas. | All `7/7` lattices verified (`fincke_pohst_all_7_lattices_verified: true`, `fincke_pohst_r5_stretched_z16_tau: 30`) in `results.json`. |

---

## 2. P2 Closure Matrix (`15 / 15` Closed)

- **`P2-1`:** Regenerated §4.1 R5-null SQNR ranges verbatim from `results.json` (`INT4 22.46–22.51`, `NVFP4 20.47–20.52`, `E_8^2 23.13–23.16`, `RM14 23.29–23.32`, `BW_16 23.34–23.37`, `RM24 23.24–23.30`).
- **`P2-2`:** Printed measured `Z^16` Voronoi NSM shaping gain `+0.0043 dB` alongside theory `0.0000 dB` (`1/12`).
- **`P2-3`:** Updated `NVFP4 / BW_16` outlier MSE ratio `0.102873 / 0.055688 = 1.8473` -> `1.85x`.
- **`P2-4`:** Clarified `BW16Hadamard.lean` §7 docstrings as exact `Nat` arithmetic checks anchored to §5 `d_min^2` theorems & `verify_bw16_had16.py` Gauss–Jordan / Fincke–Pohst verification.
- **`P2-5`:** Replaced `"isometric"` -> `"similar (×√2)"` and `"even unimodular-shell"` -> `"even, det(Gram) = 256"` in `REPORT.md`.
- **`P2-6`:** Aligned GSR-64 comment in `verify_bw16_had16.py` with column sign-flip `(H_64 / 8) * diag(+-1)`.
- **`P2-7`:** Added `_require(had163_in_rm24 == list(range(16)))` and exhaustive `2^11 = 2,048`-codeword RREF `RM(2,4)` span check in `verify_bw16_had16.py`.
- **`P2-8` & `P2-9`:** Raised `measure_voronoi_nsm()` to chunked `n_samples=16384` (`batch_size=2048`), resolving `G(RM14) = 0.069150 ± 0.000073` vs `G(RM24) = 0.069669 ± 0.000081` at **`4.76σ`** (`BW_16 = 0.068286 ± 0.000070` vs Conway–Sloane exact `0.068299`), and fixed comment + asserted complete 5-lattice chain `G(BW16) < G(RM14) < G(RM24) < G(E8xE8) < G(Z16)` (`>= 3.0σ`).
- **`P2-10`:** Footnoted `NVFP4` (`4.50 bpw`, idealized `float64` block-16 scale) and nominal format budgets (`4.0`/`4.125`/`4.1875 bpw`) in both `verify_bw16_had16.py` and `REPORT.md`.
- **`P2-11` & `P2-15`:** Fixed `_quantize_dequantize_block` docstring (`rms * 0.26`, `amax / 7.0`, `±7.5 · vol^(1/16)` Voronoi outer bound), documented pre-clip CVP exactness vs coordinate-wise saturation, and measured/emitted `clipped_coord_frac_mean` & `clipped_block_frac_mean` in `results.json` and `REPORT.md`.
- **`P2-12`:** Added universal theorem `LambdaA_RM24_neg` to `BW16Hadamard.lean` + `#print axioms BW16Had16.LambdaA_RM24_neg` to `VerifyAxioms.lean` (`58/58` public theorems verified), and refined `H16_automorphism_BW16` docstring to distinguish inclusion vs involutive bijectivity (`H16_automorphism_BW16_involutive`).
- **`P2-13`:** Added reproducible verification commands block and updated complete 9-file SHA-256 inventory in `REPORT.md`.
- **`P2-14`:** Relabeled `H_4 ⊗ Had.16.3` in `REPORT.md` §4.3 as an explicit **untested follow-up hypothesis**.

---

## 3. Verification Receipts

- **Pure-`Init` Lean `4.36.0` (isolated temp copy):**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS (`58/58` public theorems**, bidirectional match with `BW16Hadamard.lean`: `9` `[]`, `19` `[propext]`, `30` `[propext, Quot.sound]`, **`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`**).
  - `lake env leanchecker --fresh BW16Hadamard`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
- **`3x -I` Zero-Env-Pin Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS -u VECLIB_MAXIMUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - **Full 5-seed (`-I -B` / `-I -O -B` / `-I -B -W error`):** **3/3 PASS BIT-IDENTICAL** (`canonical_sha256 = fbf5cc918c888d1bf88fa4570e01dfb44355b01c2aa5802a7983d21e5b0db6e0`, `VmHWM = 57.36 / 64.55 / 57.26 MiB <= 100 MiB`, `wall = 10.397 / 11.806 / 10.643s`).
  - **`--selftest` (`-I -B` / `-I -O -B` / `-I -B -W error`):** **3/3 PASS BIT-IDENTICAL** (`canonical_sha256 = adf2f196f8c1e3235b715165f883f99fe6eb7d358b92d7c5559d8e828e706436`, `VmHWM = 57.29 / 65.25 / 57.12 MiB <= 100 MiB`, `wall = 7.642 / 9.562 / 7.906s`).
- **`aletheia audit-check` (`--lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors`):** **PASS (`rc=0`, `0` findings, `0` notices across all `9` files; `0` `.lake`, `0` `__pycache__`)**.

---

## 4. Final Study File SHA-256 Manifest (9 Files)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `BW16Hadamard.lean` | 1,748 | 81,414 | `cb93aa9fc60ec4d008a495aef68b91183a90e67feacd2eb3c45e20cb7bd2e2c3` |
| `VerifyAxioms.lean` | 65 | 2,786 | `48f7f8b3ff188835350dadf5ab941ba0fc53db1f3aaeff49c7eba30b958aa33c` |
| `lakefile.toml` | 9 | 165 | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| `lake-manifest.json` | 6 | 151 | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_bw16_had16.py` | 1,755 | 77,254 | `0b132e11e62514f372349fe4c64165128e120a82a9bc97901243658757df77e0` |
| `vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json` | 1,610 | 41,624 | `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` |
| `results.json` | 2,670 | 106,421 | `933a4d4074598aba8b904499fd3602b2f067205896bf630ca4f2e0d412648fed` |
| `REPORT.md` | 160 | 25,730 | `6708f2a9895e4c17bd69503838649fe2f6f77ae2d45b82d9d43aef0cb8f14ec8` |
