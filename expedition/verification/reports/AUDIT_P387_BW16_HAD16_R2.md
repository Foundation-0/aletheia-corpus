# Blinded External Audit Report — `EXP-P387-BW16-HAD16` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`9` files, `8,025` lines, `335,570` B: `58/58` Pure-`Init` Lean `4.36.0` theorems in `BW16Hadamard.lean` + `VerifyAxioms.lean`, exact-$\mathbb{Q}$ LLL/Fincke–Pohst oracle + 180-proof CVP ground truth + 5-seed CPU quantizer benchmark in `verify_bw16_had16.py`, vendored Selenite receipt, `results.json`, `REPORT.md`; `Law 4: N0`)
- **Audit Round:** `R2` (Independent Blinded External Adversarial Re-Audit, `SOP-11` / `H4` non-Claude quantization/systems domain, strictly CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T12:11:10Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --timeout 900 --cwd $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/r2 --prompt $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/qwen_r2.log`, `rc=0`, `elapsed=624.0s`, `19` turns / `623,317 ms`, `34` read-only tool calls [`23` `read_file` in `<=500L` slices, `11` `grep_search`], `is_error=False`, `homing=ORBITING p_fail=0.26 score=+0.49 (0.3ms)`; `prompt_bytes=10,907` `prompt_sha256=c256ee248d134c54e67b5832efc006d2808c590be64c110756514ab43b20d0f9`, `prior_checklist_sha256=315314cdf5a9545b453ee4f91c7fd170af6fc71c43a86c678ddb617268e980ec`, `raw_log_bytes=220,434` `raw_log_sha256=22df33a37d44b79fdc69f6101a45ae588c995e4beff65b939eee66d2960a632e`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_BW16_HAD16_R2_QWEN.md` [`64` lines, `11,152 B`, `sha256:af41c5965e0ff9e25010db68bf9583439948a426b4f1c82d7143a0ae5b2e4109`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 2 | P2: 2` — ALL `20/20` R1 findings [`5/5` P1 + `15/15` P2] are **VERIFIED CLOSED** and `58/58` Lean theorems are **SOUND** with `0` `P0` defects; external blinded R2 returned `NEEDS-FIX` [`P0: 0 | P1: 1 | P2: 2`], all confirmed by router cross-check, plus `1` router-discovered **`P1` (`P1-2`)**: `verify_bw16_had16.py:1727` prints non-deterministic `rss=... | wall=...` telemetry onto `stdout`, failing `aletheia audit-check --scripts verify_bw16_had16.py` R4 3-mode parity [`r4_scripts_passed=0/1`, `stdout_bit_identical=False`])

---

## 1. Audited Target SHA-256 Manifest (`9` Target Files)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p387_bw16_had16/BW16Hadamard.lean` | 1,748 | 81,414 | `cb93aa9fc60ec4d008a495aef68b91183a90e67feacd2eb3c45e20cb7bd2e2c3` |
| `p387_bw16_had16/VerifyAxioms.lean` | 65 | 2,786 | `48f7f8b3ff188835350dadf5ab941ba0fc53db1f3aaeff49c7eba30b958aa33c` |
| `p387_bw16_had16/lakefile.toml` | 9 | 165 | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| `p387_bw16_had16/lake-manifest.json` | 6 | 151 | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| `p387_bw16_had16/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p387_bw16_had16/REPORT.md` | 160 | 25,730 | `6708f2a9895e4c17bd69503838649fe2f6f77ae2d45b82d9d43aef0cb8f14ec8` |
| `p387_bw16_had16/results.json` | 2,670 | 106,421 | `933a4d4074598aba8b904499fd3602b2f067205896bf630ca4f2e0d412648fed` |
| `p387_bw16_had16/verify_bw16_had16.py` | 1,755 | 77,254 | `0b132e11e62514f372349fe4c64165128e120a82a9bc97901243658757df77e0` |
| `p387_bw16_had16/vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json` | 1,611 | 41,624 | `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` |
| **Snapshot Parity:** Pre- and post-audit `diff -rq` vs target | 8,025 | 335,570 | `PRE_RO_PARITY_RC=0`, `POST_RUN_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Standalone Lean `4.36.0` Kernel & Axiom Replay (isolated copy `lean_verify/`):**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`58/58` public theorems covered, exact ordered 1-to-1 match with all `58` `theorem` declarations in `BW16Hadamard.lean`: `9` `[]`, `19` `[propext]`, `30` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
  - `lake env leanchecker --fresh BW16Hadamard`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Comment-stripped keyword hygiene check (`sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical.choice`): `0` occurrences in code.
- **Zero-Env `3x -I` Python Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, isolated copy `py_verify/`):**
  - Full 5-seed `-I -B`: **PASS** (`canonical_sha256=fbf5cc918c888d1bf88fa4570e01dfb44355b01c2aa5802a7983d21e5b0db6e0`, `rss=59.29 MiB`, `wall=11.35s`, real `11.430s`).
  - Full 5-seed `-I -O -B`: **PASS** (`canonical_sha256=fbf5cc918c888d1bf88fa4570e01dfb44355b01c2aa5802a7983d21e5b0db6e0`, `rss=64.92 MiB`, `wall=12.81s`, real `13.131s`).
  - Full 5-seed `-I -B -W error`: **PASS** (`canonical_sha256=fbf5cc918c888d1bf88fa4570e01dfb44355b01c2aa5802a7983d21e5b0db6e0`, `rss=59.32 MiB`, `wall=12.19s`, real `12.274s`).
  - `--selftest` `-I -B` / `-I -O -B` / `-I -B -W error`: **PASS (`3/3`)** (`canonical_sha256=adf2f196f8c1e3235b715165f883f99fe6eb7d358b92d7c5559d8e828e706436`, `rss=59.03 / 66.46 / 57.44 MiB`, `wall=8.128 / 8.758 / 8.136s`).
  - `cmp -s` against committed `studies/p387_bw16_had16/results.json`: **EXACT MATCH (`RC=0`)** (`933a4d4074598aba8b904499fd3602b2f067205896bf630ca4f2e0d412648fed`); independent `canonical_sha256` recomputation (`indent=2`, `sort_keys=True`, excluding `runtime_diag`) exact match (`fbf5cc91...`).
- **Static, Host-Hygiene, & R4 `--scripts` Gate (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ...`):**
  - Without `--scripts` (`studies/p387_bw16_had16 --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors`): **PASS (`rc=0`, `0` findings)** across all `9` files (`files_scanned=9`, `py_files_scanned=1`, `json_files_scanned=3`, `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `symlink_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`).
  - With `--scripts` (`py_verify/verify_bw16_had16.py`): **FAIL (`rc=1`, `P1-2`)** — `all_exit_zero=true`, `skip_parity=true`, **`stdout_bit_identical=false`**, `r4_scripts_passed=0/1` (`modes.B.stdout_sha256=31e50e489cee1fb07c7ee14314a61b3695eaa9296d153fd201381a09fbe00952` [`515 B`], `modes.O_B.stdout_sha256=68fd0e0ce6e3f57e7343e6e3d9e32533c0220e4ab1053f3c4a686efd23be3177` [`514 B`], `modes.B_Werror.stdout_sha256=9c131b1f2f8f90a7ffc5ead459300d471110ff2e70cae7a1bd91eacbb06b0f9a` [`515 B`]).
  - Blinded external critique `scratch/BLIND_AUDIT_P387_BW16_HAD16_R2_QWEN.md` (`--safety-scan --include-host-hygiene`): **PASS (`rc=0`, `0` findings)**.

---

## 3. R1 Remediation Closure Matrix (`20/20` Findings CLOSED)

| R1 ID | Status | Verified `file:line` Closure Evidence |
|---|---|---|
| **P1-1** | **CLOSED** | `REPORT.md:107` now prints `23.337559 dB`, matching `results.json:1521` (`fwht16`) and `results.json:1797` (`none`) bit-for-bit (`out=0.005726`, `cos=0.997691`, `ww=0.219112`; heavy-tail `23.346839`/`0.042947`/`0.225399` at `:1891,2167`; `Lambda_A(RM(1,4))` shift `23.302708` vs `23.284433` at `:1845,1566`). |
| **P1-2** | **CLOSED** | `verify_bw16_had16.py:1119-1280` (`run_cvp_verification_tests`) verifies all `5` decoders (`D16`, `E8xE8`, `LambdaA_RM14`, `BW16_int`, `LambdaA_RM24`) across `64` fixed points (`:1150-1161`), `16` open-Voronoi-ball perturbations (`0.45*d_min`, `:1164-1172`), `256` continuous Gaussian membership + `16` translation-equivariance checks (`:1174-1187`), `32` dyadic exact-$\mathbb{Q}$ basis-integrality + `180` global Fincke–Pohst CVP optimality proofs (`32` dyadic + `4` continuous `f64` per decoder, `:1190-1222`), and `3` R5 negative controls (`:1224-1267`: `16/16` `+2 e_0` split, `5/5` shortest-vector shifts caught, `35/64` parity-free violations); `results.json:186-248` `status: PASS`. |
| **P1-3** | **CLOSED** | Vendored Apache-2.0 receipt at `vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json` (`41,624 B`, `SHA-256: 6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a`; lines `6-13`: `18.2072`, `18.4166`, `5.4103`, `5.4726`). `_read_regular_file_nofollow` (`:98-131`) & `_load_vendored_selenite_receipt` (`:134-199`) verify SHA-256, reject dup keys/`NaN`/bools/CRLF, and derive `623/10000` (`0.0623`), `1047/5000` (`209.4 MB`), and `1/5000` (`0.0002`); `REPORT.md:32-40` & `results.json:155-179` explicitly phrase the gap as *"consistent with ... within 4-decimal receipt rounding, unquantized-tensor weighting, and entropy-coding granularity"*. |
| **P1-4** | **CLOSED** | `verify_bw16_had16.py:24-32` sets `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, `MKL_NUM_THREADS`, `NUMEXPR_NUM_THREADS`, `VECLIB_MAXIMUM_THREADS` to `"1"` before `import numpy as np` (`:46`), and `:1699` enforces `rss_mib <= 100.0`; confirmed live across all `6` zero-env `env -u` runs (`57.44–66.46 MiB`). *(See `P2-2` for comment wording nuance.)* |
| **P1-5** | **CLOSED** | `verify_bw16_had16.py:536-678` implements exact-$\mathbb{Q}$ Gram–Schmidt, LLL (`|det U|=1`, `U B == B_LLL`), and exhaustive Fincke–Pohst minimal-shell search (`_exact_fincke_pohst_min_shell`) on all `7` lattices (`:853-863`), cross-checked against combinatorial RM counts (`:828-833,897-903`) plus an R5 stretched-$\mathbb{Z}^{16}$ control (`tau=30`, `:890-894`); `results.json:48-133` logs `min_shell_verification: exact_q_lll_fincke_pohst` and node counts (`153/564/1470/1697/7721/15839/14115`). |
| **P2-1** | **CLOSED** | `REPORT.md:103` matches `results.json:2251-2622` across all `6` R5-null ranges (`INT4 22.46–22.51`, `NVFP4 20.47–20.52`, `E8^2 23.13–23.16`, `RM14 23.29–23.32`, `BW16 23.34–23.37` span `0.032`, `RM24 23.24–23.30`). |
| **P2-2** | **CLOSED** | `REPORT.md:75` prints measured `Z16` Voronoi `0.08325 ± 0.00015` and `+0.0043 dB (theory 0.0000 dB, 1/12)`, matching `results.json:2655-2660`. |
| **P2-3** | **CLOSED** | `REPORT.md:123` updates `1.84x` → `1.85x` (`0.102873 / 0.055688 = 1.8473`, matching `results.json:872,787`). |
| **P2-4** | **CLOSED** | `BW16Hadamard.lean:1694-1702` anchors §7 (`hermite_gamma16_*`, `BW16_vs_LambdaRM14_exact_ratios`, `:1719-1746`) explicitly to §5 `d_min^2` theorems and `verify_bw16_had16.py`'s exact-$\mathbb{Q}$ Gauss–Jordan & Fincke–Pohst checks. |
| **P2-5** | **CLOSED** | `REPORT.md:24,81` states `similar (×√2)` and `even, det(Gram) = 256` (removing `"isometric"` and `"unimodular-shell"`). |
| **P2-6** | **CLOSED** | `verify_bw16_had16.py:1346-1349` aligns comment `(H_64 / 8) * diag(+-1)` (right/column sign flip) with `h64 * signs[None, :]`. |
| **P2-7** | **CLOSED** | `verify_bw16_had16.py:796` asserts `had163_in_rm24 == list(range(16))`, and `:446-455` exhaustively verifies `len(rref_span) == 2048 and rref_span == rm24_set`. |
| **P2-8** | **CLOSED** | `verify_bw16_had16.py:1594-1604` fixes comment ordering and asserts all `5` lattices: `BW16_int < LambdaA_RM14 < LambdaA_RM24 < E8xE8 < Z16`. |
| **P2-9** | **CLOSED** | `verify_bw16_had16.py:1286` raises `n_samples=16384` (chunked `batch_size=2048`); `:1605-1609` enforces `rm14_rm24_z >= 3.0`; `results.json:2662` & `REPORT.md:28` record `4.76σ` (`0.06915 ± 0.00007` vs `0.06967 ± 0.00008`). |
| **P2-10** | **CLOSED** | `REPORT.md:95,105` labels `Nominal 4.0 bpw Lattices / 4.5 bpw NVFP4*` and footnotes `NVFP4` (`4b + 8b/16` rate, idealized `f64` `amax/6` scale) plus nominal budget vs output entropy. |
| **P2-11** | **CLOSED** | `verify_bw16_had16.py:1382-1384,1459-1469` documents pre-clip exact CVP and tracks `clipped_coord_frac` / `clipped_block_frac`; `REPORT.md:118` matches `results.json:780-781` (`0.000195` / `0.003125` = `4/1280`) and `:676-677` (`0.000439` / `0.007031` = `9/1280`). |
| **P2-12** | **CLOSED** | `BW16Hadamard.lean:1591-1595` clarifies `#52` (`H16_automorphism_BW16`) proves `Q_16(BW_16^int) ⊆ BW_16^int` with surjectivity/bijectivity from `#53` (`H16_automorphism_BW16_involutive`); `LambdaA_RM24_neg` (`:888-903`) is proved and audited in `VerifyAxioms.lean:50`. |
| **P2-13** | **CLOSED** | `REPORT.md:141-160` provides full CPU-only commands for isolated Lean `4.36.0` build/axioms/`leanchecker`, zero-env `3x -I` parity, and `aletheia audit-check`. |
| **P2-14** | **CLOSED** | `REPORT.md:122` explicitly labels `H_4 ⊗ Had.16.3` as **"Untested follow-up hypothesis ... (not benchmarked in `results.json`)"**. |
| **P2-15** | **CLOSED** | `verify_bw16_had16.py:1377-1384` docstring (`delta = amax / 7.0`, clip `±7.5 · vol^(1/16)`) matches implementation `:1409,1436,1462`. |

---

## 4. Enumerated R2 Findings (`0 P0 | 2 P1 | 2 P2`)

### `[P0]` Critical — None

Zero Lean soundness loopholes (`58/58` Pure-`Init` theorems verified live via `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`), zero exact-$\mathbb{Q}$ LLL/Fincke–Pohst/CVP algorithmic bugs (adversarially re-derived line-by-line: exact integer interval bounds `(lo, hi)`, strict `<` leaf check in `_exact_cvp_prove_optimal`, exact `Fraction(float)` conversion, zero vacuous checks), zero data leakage, and zero fabricated metrics.

### `[P1]` Significant (`2` Defects)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P1-1** *(Ext. `P1-NEW-1`, confirmed)* | `REPORT.md:118`; `verify_bw16_had16.py:1462`; `results.json` | **Unbacked `"22.31 dB"` `±7.0 · vol^(1/16)` clip-tightening claim missing from code and `results.json`.** `REPORT.md:118` states: *"Tightening lattice clipping to `±7.0 · vol^(1/16)` only increases `BW_16 + FWHT64` to `22.31 dB`, confirming `+0.87 dB` over `INT4` is conservative."* Neither `verify_bw16_had16.py` (`bound = 7.5 * vol_root` hardcoded at `:1462`) nor `results.json` computes or records a `±7.0 · vol^(1/16)` clip ablation (`22.31` / `22.308593` is absent from `results.json`). *(Router live check using `py_verify` confirmed `np.clip(y, -7.0 * vol_root, 7.0 * vol_root)` yields **`22.308593 dB`**, so the mathematical fact is genuine rather than fabricated, but the study's own script/JSON does not reproduce it.)* | Leaves a headline robustness figure in `REPORT.md` unverified by `verify_bw16_had16.py` and absent from `results.json`. | Add an explicit `clip_7p0_vol_ablation` check inside `verify_bw16_had16.py` (persisted to `results.json`) OR remove the uncomputed `22.31 dB` sentence from `REPORT.md:118`. |
| **P1-2** *(Router discovery)* | `verify_bw16_had16.py:1727`; `REPORT.md:157-159` | **`aletheia audit-check --scripts verify_bw16_had16.py` FAILS R4 3-mode parity (`r4_scripts_passed=0/1`, `stdout_bit_identical=False`).** `verify_bw16_had16.py:1727` prints live runtime telemetry (`\| rss={rss_mib} MiB \| wall={wall_s}s`) onto `stdout`. Under `aletheia audit-check --scripts verify_bw16_had16.py`, all 3 `-I` modes exit `0` with identical `canonical_sha256` (`fbf5cc91...`), yet stdout SHA-256 differs (`-I -B` `31e50e48...` [`515 B`], `-I -O -B` `68fd0e0c...` [`514 B`], `-I -B -W error` `9c131b1f...` [`515 B`]), returning `status=FAIL (rc=1)`. (`REPORT.md:157-159` omitted `--scripts`.) | Automated Aletheia R4 deterministic script-parity gate fails out-of-the-box on `verify_bw16_had16.py`. | Keep `stdout` strictly deterministic (`EXP-P387-BW16-HAD16 PASS \| canonical_sha256=...` + deterministic tables), emit `rss=... \| wall=...` on `sys.stderr`, pass `audit-check --scripts verify_bw16_had16.py` (`1/1`), and update `REPORT.md:157-159`. |

### `[P2]` Minor / Polish (`2` Defects)

| ID | File:Lines | Evidence & Mechanism | Recommended Fix |
|---|---|---|---|
| **P2-1** *(Ext. `P2-NEW-1`, confirmed)* | `REPORT.md:26,80,81`; `results.json:58,82` | **4-decimal double-rounding of `BW_16` / `DualTower` coding gain (`+4.5155 dB` vs `+4.5154 dB`).** Exact `10 * log10(2^24) / 16 = 4.515449934960...` rounds to `4.5154` at 4 decimal places; `REPORT.md:26,80,81` double-rounded the 6-decimal JSON entry `4.51545` (`results.json:58,82`) to `+4.5155 dB`. All other coding-gain cells (`1.8814`, `2.6340`, `3.0103`, `4.1392`, `0.0000`, `-2.6340`) round accurately. | Replace `+4.5155 dB` → `+4.5154 dB` at `REPORT.md:26,80,81`. |
| **P2-2** *(Ext. `P2-NEW-2`, confirmed)* | `verify_bw16_had16.py:22-32` | **BLAS/OpenMP comment overstates conditional default semantics.** Comment `:22-23` reads `"Pin BLAS/OpenMP thread pools to 1 BEFORE importing numpy"`, whereas `:31` checks `if not os.environ.get(_blas_env):` (honoring any non-empty external setting such as `OPENBLAS_NUM_THREADS=16`). Non-blocking due to fail-closed `rss_mib <= 100.0` (`:1699`) and `env -u` repro (`REPORT.md:151-154`). | Clarify comment `:22-23` as `"Default unset/empty BLAS/OpenMP thread pools to 1..."` (or set `os.environ[_blas_env] = "1"` unconditionally). |

---

## 5. Lean `4.36.0` (`58/58` Theorems) & Exact-$\mathbb{Q}$ Verification Summary

- **Lean `4.36.0` (`BW16Hadamard.lean` `1,748L` + `VerifyAxioms.lean` `65L`):** All **`58/58`** public theorems are **SOUND** (`§1–2`: `16`, `§3`: `17`, `§4`: `12` incl. new `LambdaA_RM24_neg` at `:888-903`, `§5`: `7`, `§6`: `3`, `§7`: `3`), with exact 1-to-1 ordered match in `VerifyAxioms.lean:8-65`, `lake build` `7/7` (`0` warnings), `leanchecker --fresh` `RC=0` on both modules, and `9` `[]` / `19` `[propext]` / `30` `[propext, Quot.sound]` (`0` forbidden axioms).
- **Exact-$\mathbb{Q}$ LLL / Fincke–Pohst / Security & Parity:** `_lll_reduce_q` (`:560-597`), `_exact_int_interval_for_sq` (`:600-618`), `_exact_fincke_pohst_min_shell` (`:621-678`), `_exact_cvp_prove_optimal` (`:681-731`), `_read_regular_file_nofollow` (`:98-131`, segment-by-segment `O_DIRECTORY|O_NOFOLLOW` + pre/post `fstat`), `_load_vendored_selenite_receipt` (`:134-199`, SHA-256 + strict JSON/type checks), `_write_bytes_atomic_nofollow` (`:1650-1672`), and all numeric cells in `REPORT.md` <-> `results.json` (except `P1-1` & `P2-1`) match bit-for-bit.

---

## 6. R3 Exit Bar

1. **`P1-1`:** Either compute & persist the `±7.0 · vol^(1/16)` clip ablation inside `verify_bw16_had16.py` + `results.json` OR remove the uncomputed `22.31 dB` sentence from `REPORT.md:118`.
2. **`P1-2`:** Move `rss={rss_mib} MiB | wall={wall_s}s` at `verify_bw16_had16.py:1727` from `stdout` to `sys.stderr` so `aletheia audit-check --scripts verify_bw16_had16.py` passes R4 3-mode parity (`r4_scripts_passed=1/1`, `stdout_bit_identical=True`), and update `REPORT.md:157-159` accordingly.
3. **`P2-1` & `P2-2`:** Fix `+4.5155 dB` → `+4.5154 dB` (`REPORT.md:26,80,81`) and align `verify_bw16_had16.py:22-23` comment with `:31` (or pin unconditionally).
4. Re-verify Lean + zero-env `3x -I` + `aletheia audit-check --scripts` (`0` findings, `r4_scripts_passed=1/1`) before R3 sign-off.
