# Blinded External Audit Report — `EXP-P387-BW16-HAD16` (Round 1)

- **Target:** `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`57/57` Pure-`Init` Lean `4.36.0` theorems in `BW16Hadamard.lean`, exact-$\mathbb{Q}$ oracle + 5-seed CPU quantizer benchmark in `verify_bw16_had16.py`, `results.json`, `REPORT.md`; `Law 4: N0`)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` non-Claude quantization/systems domain, strictly CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T11:36:29Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/r1 --prompt $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/qwen_r1.log`, `rc=0`, `elapsed=682.4s`, `9` turns / `681,592 ms`, `28` read-only tool calls [`18` `read_file` in `<=480L` slices, `10` `grep_search`], `is_error=False`, `homing=CONVERGING p_fail=0.14 score=+0.73`; `prompt_bytes=6,942` `prompt_sha256=b18404ebd1fef8ca795a1f56276a0b9dd8ba8e999222673f1a26f8323144af28`, `raw_log_bytes=275,302` `raw_log_sha256=d9784095aec8d2c51bb60c44d406bcc0b12cf9089f67a55a621b6ad658cc03bb`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_BW16_HAD16_R1_QWEN.md` [`153` lines, `20,954 B`, `sha256:a2ed287f7acf58f110fcf85b7eb3cdf12ee55a1629f0c0320cc2b77291ef5f1c`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 5 | P2: 15` — external blinded R1 returned `NEEDS-FIX` with `P0: 0 | P1: 5 | P2: 14`; independent router cross-check verified `0` `P0` defects, confirmed `4/5` external `P1`s [`P1-1`, `P1-2`, `P1-3`, `P1-5`] and all `14` external `P2`s, **rebutted & downgraded** external `P1-4` to `P2-15` after live ablation proved `+0.87 dB` is NOT range-inflated, and **uncovered `1` new `P1` (`P1-4`)**: missing `OPENBLAS_NUM_THREADS=1` pin before `import numpy` crashes full 5-seed `python3 -I -O -B` at `VmHWM=101.77 MiB > 100 MiB`!)

---

## 1. Audited Target SHA-256 Manifest (8 Target Files)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p387_bw16_had16/BW16Hadamard.lean` | 1,720 | 80,023 | `a5f6628ec43e3502189ce6fce4c4fb7a6cfe9e8e293d97231b80e626a81a2e81` |
| `p387_bw16_had16/VerifyAxioms.lean` | 64 | 2,745 | `76e18547c4c5d6b9f93d9ea0fd3cee8c0c9098f16687671b27ef032fecddf5df` |
| `p387_bw16_had16/lakefile.toml` | 9 | 165 | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| `p387_bw16_had16/lake-manifest.json` | 6 | 151 | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| `p387_bw16_had16/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p387_bw16_had16/REPORT.md` | 125 | 19,458 | `90709cc0f2a383576f5e092812a0a66283b7a8180f91e9dda9e26f578a3cf871` |
| `p387_bw16_had16/results.json` | 2,420 | 94,759 | `c717263901fe80c028392fad0d68e3cc4d79a6918f70c13e1b36504bfb6297e7` |
| `p387_bw16_had16/verify_bw16_had16.py` | 1,030 | 44,784 | `5e34068d83b3b59ad4964efcf9858b9dbbad23cef1ed8660a8bc958d991b7736` |
| **Snapshot Parity:** Pre- and post-audit `diff -rq` vs target | 8 | 242,110 | `SNAPSHOT_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Standalone Lean `4.36.0` Kernel & Axiom Replay (isolated copy `lean_verify/`):**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`57/57` public theorems covered, bidirectional match with all `57` public `theorem` decls in `BW16Hadamard.lean`: `9` `[]`, `19` `[propext]`, `29` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
  - `lake env leanchecker --fresh BW16Hadamard`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Keyword hygiene grep (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice`): `0` code uses (comments only).
- **3x Isolated Python Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - **Default env (UNPINNED BLAS threads, `nproc=16`):**
    - Full 5-seed `-I -B`: **PASS** (`canonical_sha256=6fbfa5cc1c4d7cb552759be278fcff7a79c006d4934429f399de6e04ae1f26f1`, `rss=70.76 MiB`, `wall=19.025s`).
    - Full 5-seed `-I -O -B`: **FAIL (`P1-4`)** — `RuntimeError: VERIFICATION_FAILED: Peak VmHWM exceeded 100 MiB budget: 101.77 MiB` (`verify_bw16_had16.py:974`).
    - Full 5-seed `-I -B -W error`: **PASS** (`canonical_sha256=6fbfa5cc...`, `rss=60.44 MiB`, `wall=22.323s`).
    - `--selftest` `-I -B` / `-I -O -B` / `-I -B -W error`: **PASS** (`canonical_sha256=d5226632983468bc76e2503427f10969dca794da557a5113fb01c68c1f0cca0d`, `rss=94.59 / 64.62 / 56.75 MiB`, `wall=8.802 / 6.277 / 6.092s`).
  - **Pinned single-thread BLAS (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`):**
    - Full 5-seed `-I -B` / `-I -O -B` / `-I -B -W error`: **PASS (`3/3` BIT-IDENTICAL)** (`canonical_sha256=6fbfa5cc1c4d7cb552759be278fcff7a79c006d4934429f399de6e04ae1f26f1`, `rss=54.82 / 64.11 / 56.50 MiB`, `wall=6.416 / 7.603 / 6.711s`).
  - **Disk `results.json` `canonical_sha256` recomputation:** Exact match (`6fbfa5cc1c4d7cb552759be278fcff7a79c006d4934429f399de6e04ae1f26f1`).
- **Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ... --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`rc=0`, `0` findings)** on `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`files_scanned: 8`, `py_files_scanned: 1`, `json_files_scanned: 2`, `lean_files_checked: 2`, `lean_findings_count: 0`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `safety_findings_count: 0`, `symlink_count: 0`, `ancestor_permission_findings_count: 0`).
  - **PASS (`rc=0`, `0` findings)** on `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_BW16_HAD16_R1_QWEN.md`.

---

## 3. Executive Summary & Core Mathematical Verification

The core algebraic, formal, and empirical findings of `EXP-P387-BW16-HAD16` (`N0`) are **mathematically sound and free of any `P0` unsoundness or data leakage**:
1. **Pure-`Init` Lean `4.36.0` (`57/57` theorems SOUND):** Universal proofs over `Fin 4 → Int` and `Fin 16 → Int` (infinitely many integer vectors, zero Mathlib, zero `sorryAx`/`Classical.choice`/`ofReduceBool`) establish:
   - Unnormalized $H_4$, $H_{16} = H_4 \otimes H_4$, and Sloane `Had.16.3` orthogonality, dyadic involution, Parseval identity, and non-vacuity control (`perturbed_H4_not_orthog`).
   - Exact natural-index bijection $\pm\mathrm{rows}(H_{16}) \leftrightarrow \mathrm{RM}(1,4) \leftrightarrow \mathrm{GeoRefine}\;\mathrm{D\_RM14\_MASKS}[32]$, $\mathrm{RM}(1,4)$ XOR linearity, weight enumerator (`A_0=1, A_8=30, A_16=1`), $d_{\min}=8$, self-orthogonality, and `Had163_row9_not_in_RM14` (`0x17E8`).
   - Lattice closure (`0/neg/add/int_mul` for `BW_16^int`; `0/neg/add` for `LambdaA_RM14`; `0/add` for `LambdaA_RM24`), `InBW16_iff_mod2_and_sum_mod4`, `LambdaA_RM14_minimal_eq_axes` ($\tau = 32$ exclusively $\pm 2e_k$), `BW16_strict_index2_sublattice`, `BW16_min_norm_sq` ($d_{\min}^2=8$), `LambdaA_RM24_min_norm_sq` ($d_{\min}^2=4$), and exact $Q_{16}=\frac{1}{4}H_{16}$ involutive automorphism on `BW_16^int` vs breaking `Lambda_A(RM(1,4))`.
2. **Exact-$\mathbb{Q}$ Oracle & Quantizer Parity:** `int`/`Fraction` Gauss–Jordan determinants (`vol = 1, 2048, 2, 1, 32, 4096, 2^20`), MacWilliams duality, `|det U| = 1` for $Q_{16}$ on `BW_16^int`, and dual pairing $B_{\mathrm{BW}_{16}} B_{4\mathrm{BW}_{16}^*}^T \in 4\mathbb{Z}^{16\times 16}$ are exact; all 5 CVP decoders are globally exact nearest-point algorithms, and $W_{\mathrm{white}}$ + top-1% outlier masks compute eigendecompositions/quantiles strictly from unquantized `w` (zero leakage).
3. **Why `NEEDS-FIX` (`0 P0 | 5 P1 | 15 P2`):** `5` `P1` defects prevent immediate R1 sign-off: a reproducible `101.77 MiB` `VmHWM` crash under `python3 -I -O -B` due to unpinned OpenBLAS threads (`P1-4`), a 6-decimal SQNR transcription typo in `REPORT.md:96` (`P1-1`), missing CVP membership/optimality runtime tests (`P1-2`), missing local provenance & overstatement of Catch #2's `0.0002 bpw` dilution attribution (`P1-3`), and un-searched `d_min_sq`/`kissing` constants for `D_16`/`E_8^2`/`DualTower` in the exact-$\mathbb{Q}$ oracle (`P1-5`).

---

## 4. Enumerated Findings

### `[P0]` Critical — None

Zero Lean soundness loopholes, zero forbidden axioms, zero CVP algorithmic bugs, zero data leakage, and zero fabricated results (`PORTAL_386_389_REPORT.md:52` confirms `Selenite` `5.4103` / `5.4726` bpw and `D_RM14_MASKS[32]` are real upstream figures).

### `[P1]` Significant (`5` Defects)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P1-1** | `REPORT.md:96`; `results.json:1272,1548` | **Quoted 6-decimal SQNR mismatch (`23.338340 dB` vs `23.337559 dB`).** `REPORT.md:96` states `on both Gaussian (23.338340 dB, ww=0.2191)`, whereas `results.json:1272` (`none`) and `:1548` (`fwht16`) both equal `23.337559` (`23.338340` does not occur anywhere in `results.json`). | Transcription error on an exact 6-decimal numeric claim (`none == fwht16 == 23.337559`, `ww=0.219112`, `out=0.005726`, `cos=0.997691` still hold bit-identically). | Replace `23.338340 dB` with `23.337559 dB` in `REPORT.md:96`. |
| **P1-2** | `verify_bw16_had16.py:563-640,913-940`; `REPORT.md:84` | **`"100% exact CVP decoders"` (`REPORT.md:84`) lacks runtime validation tests.** All 5 decoders (`_cvp_d_n`, `_cvp_e8_pair`, `_cvp_lambda_a_rm14`, `_cvp_bw16_int`, `_cvp_lambda_a_rm24`) are mathematically exact, but `verify_bw16_had16.py` never asserts lattice membership of decoded outputs (even `sum(z)` for `D_n`, `mod2 in RM14 ∧ sum % 4 == 0` for `BW_16^int`), `cvp(basis_row) == basis_row`, or brute-force nearest-point optimality on small samples; `:913-940` only check aggregate SQNR orderings. | Silent decoder regressions or tie/indexing bugs would pass unflagged despite the `"100% exact CVP"` claim. | Add fail-closed decoder self-tests (membership invariants, zero residual on all lattice basis rows, and brute-force neighborhood optimality cross-check on test vectors). |
| **P1-3** | `REPORT.md:35,37`; `verify_bw16_had16.py:53-54,526` | **Catch #2 stated as locally proved without vendored Selenite/GeoRefine receipts and with unsupported `"0.0002 bpw"` attribution.** `SELENITE_PACKED_BPW = Fraction(54103, 10000)` and `SELENITE_PARITY_FREE_BPW = Fraction(54726, 10000)` (`:53-54`) are hardcoded literals; `trackb_lossless_5p5bpw_sae64_receipt.json`, `glc_uni_core.c`, `glc_uni_kernels.cu`, `18.2072 GB`, `18.4166 GB`, and `+209.4 MB` are absent from the study directory, and even `$HOME/Projects/expedition/scratch/PORTAL_386_389_REPORT.md:52` (which confirms `5.4103`/`5.4726` bpw & `D_RM14_MASKS`) does not document `0.0002 bpw` as dilution from unquantized norms. | Overstates external-receipt consistency (`5.4726 - 5.4103 = 0.0623 ≈ 0.0625`) as locally proved and introduces an unverified attribution (`0.0002` dilution) and unverified GB/MB deltas. | Cite `PORTAL_386_389_REPORT.md` / upstream commit+SHA-256 explicitly, phrase `0.0623 ≈ 1/16` as *consistent with* `1/16 bpw` parity overhead, and remove or verify the `0.0002` / `209.4 MB` figures directly against the upstream receipt. |
| **P1-4** *(Router discovery)* | `verify_bw16_had16.py:31,974` | **Missing single-thread BLAS env pin crashes full 5-seed `python3 -I -O -B` above the `100 MiB` `VmHWM` gate (`101.77 MiB`).** `verify_bw16_had16.py:31` imports `numpy` without setting `OPENBLAS_NUM_THREADS=1` / `OMP_NUM_THREADS=1`. On a 16-core host, OpenBLAS thread pools drive `VmHWM` nondeterministically to `70.76 MiB` (`-I -B`), **`101.77 MiB` -> `RuntimeError: VERIFICATION_FAILED`** (`-I -O -B`), and `94.59 MiB` (`--selftest` `-I -B`), while slowing execution `3x` (`19.0–22.3s` vs `6.4–7.6s` pinned). (`P387_BW16_HAD16_RECEIPT.md:56-58` masked this by running `--selftest` only on `-I -O -B` and `-I -B -W error`.) | Fails full 5-seed `3x -I` deterministic parity gate out-of-the-box without external env overrides. | Set `os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")` (plus `OMP_NUM_THREADS`, `MKL_NUM_THREADS`, `NUMEXPR_NUM_THREADS`) before `import numpy as np` at the top of `verify_bw16_had16.py`. |
| **P1-5** | `verify_bw16_had16.py:441-456,476-493`; `REPORT.md:72-78` | **`d_min_sq` and `kissing` in `run_exact_q_oracle()` are asserted literals, never searched from lattice bases.** `run_exact_q_oracle()` computes only `det_b` (`vol`) from `_exact_lattice_bases()`; `d_min_sq` and `kissing` come directly from `expected_specs` (`:441-449`) and arithmetic formulas (`:452-456`) without a shortest-vector / minimal-shell search. `D16` (`2, 480`), `E8xE8` (`2, 480`), and `DualTower_4BW16star` (`16, 4320`) lack both Lean proofs and Python shell search. | `REPORT.md:70-78` presents all 7 rows under §3 `Exact-Q Oracle` verification even though 3 lattices' `d_min^2` and `tau` are unverified classical textbook constants. | Add an exact shortest-vector / LLL-or-bounded-box shell enumeration in `run_exact_q_oracle()` (or explicitly mark `D16`/`E8xE8`/`DualTower` `d_min^2`/`tau` as classical inputs outside Lean/Python verification). |

*(Rebutted & Downgraded External `P1-4` → `P2-15`: External R1 flagged `verify_bw16_had16.py:726,772,797` because lattices use `delta = amax / 7.0` + `bound = 7.5 * vol_root` while `int4_z16` uses `[-7, 7]` (`±amax`), claiming an uncontrolled ~7% range advantage inflates `+0.87 dB over INT4`. **Router ablation proved this claim false on impact:** `delta = amax / 7.0` already matches 16D cell covolume `delta^16` identically (`bound = 7.5 * delta` is the outer Voronoi edge of 15 levels `[-7..7]`); tightening lattice clipping strictly to `±7.0 * vol_root` (`±amax`) **increases** `BW_16 + FWHT64` SQNR (`22.269 → 22.309 dB`, `+0.907 dB` over `INT4`), no-clip gives `22.264 dB`, and matching `amax / 7.5` widens the lead to **`+1.060 dB`** (`22.915 vs 21.855 dB`). Thus `+0.87 dB` is conservative; only the docstring mismatch & off-lattice clipping remain -> `P2-15`.)*

### `[P2]` Minor / Precision / Hygiene (`15` Defects)

| ID | File:Lines | Defect Summary & Evidence | Recommended Fix |
|---|---|---|---|
| **P2-1** | `REPORT.md:94` | R5-null SQNR ranges wrong in 4/6 cells (`results.json` actual: `INT4 22.46–22.51` vs `22.47–22.52`, `E8 23.13–23.16` vs `23.14–23.18`, `RM14 23.29–23.32` vs `23.30–23.32`, `RM24 23.24–23.30` vs `23.24–23.27`; `BW16` & `NVFP4` match). | Regenerate `REPORT.md:94` ranges programmatically from `results.json`. |
| **P2-2** | `REPORT.md:72`; `results.json:2404` | `Z16` Voronoi NSM shaping gain prints `0.000 dB` instead of measured `-0.0042 dB`. | Print `-0.0042 dB (theory 0.000 dB)`. |
| **P2-3** | `REPORT.md:110` | `NVFP4` vs `BW_16` outlier MSE ratio `0.102873 / 0.055688 = 1.84731` rounds to `1.85x`, printed as `1.84x`. | Update `1.84x` → `1.85x`. |
| **P2-4** | `BW16Hadamard.lean:1684-1718` | §7 (`hermite_gamma16_*`, `BW16_vs_LambdaRM14_exact_ratios`) checks arithmetic on literal `Nat` definitions (`(4^16)/((2^11)^2)` etc.) disconnected from lattice predicates (`D_16`, `E_8^2`, `tau=4320/2272` not defined in Lean). | Clarify §7 docstrings as exact rational arithmetic checks anchored to §5 `d_min^2` theorems. |
| **P2-5** | `REPORT.md:24,78` | Terminology: `4(BW_16^int)^*` is *similar* (`×√2`) to `BW_16^int`, not `"isometric"`; `Λ_16` has `vol=16` (`det=256`), so `"even unimodular-shell"` is imprecise. | Write `"similar (×√2)"` and `"even, det(Gram)=256"`. |
| **P2-6** | `verify_bw16_had16.py:695-698` | Comment says `diag(+-1) * (H_64 / 8)` (left/row sign flip), code computes `h64 * signs[None, :]` (right/column sign flip; orthogonal either way). | Align comment with column sign flip (`(H_64 / 8) * diag(+-1)`). |
| **P2-7** | `verify_bw16_had16.py:305,419` | Oracle omits `_require(had163_in_rm24 == list(range(16)))` and omits checking that RREF `RM(2,4)` monomial basis spans `rm24_set`. | Add both `_require` checks. |
| **P2-8** | `verify_bw16_had16.py:913-917` | Comment `# Z^16 < Lambda_A(RM(1,4)) < E8^2 < BW_16` flips shaping-gain order (`E8^2 0.6648 < RM14 0.7835`), and `_require` omits `LambdaA_RM14`/`LambdaA_RM24`. | Fix comment and assert full `Z16 > E8xE8 > LambdaA_RM24 > LambdaA_RM14 > BW16_int` `G_nsm` order. |
| **P2-9** | `REPORT.md:29` | `G(RM14)=0.069577±0.000145` vs `G(RM24)=0.069882±0.000159` differs by `0.000305` (`1.42σ`, combined `SE=0.000215`) at `n=4096` — statistically insignificant ordering. | Add `1.4σ` caveat or raise `n_samples` (e.g. `65536`) to resolve `G(RM14)` vs `G(RM24)`. |
| **P2-10** | `REPORT.md:88-94`; `verify_bw16_had16.py:735-741` | §4.1 header `"~4.0 bpw"` includes `4.5 bpw` `NVFP4`, whose scale is unquantized `float64` (not `E4M3`); lattice `4.125`/`4.1875` are nominal format budgets rather than measured output entropy. | Footnote `NVFP4` rate (`4.5 bpw`, `f64` scale) and nominal-budget convention. |
| **P2-11** | `verify_bw16_had16.py:795-798` | Coordinate-wise `np.clip(y, -bound, bound)` breaks lattice membership on `4/1280` `BW_16` blocks under `fwht64_gsr64` (`clip_frac=0.0002`, `9/1280` under `fwht16`). | Document pre-clip CVP exactness or re-project clipped vectors onto valid lattice points. |
| **P2-12** | `BW16Hadamard.lean:854-906,1574-1579` | `H16_automorphism_BW16` docstring claims `Q_16(BW_16) = BW_16` (surjectivity comes from `#53` `H16_automorphism_BW16_involutive`, `#52` proves inclusion); `LambdaA_RM24` proves `zero`/`add` without `LambdaA_RM24_neg`. | Refine `#52` docstring and add `LambdaA_RM24_neg`. |
| **P2-13** | `REPORT.md:46-49,84,118-126` | Build/axiom/`audit-check` logs are not retained inside `studies/p387_bw16_had16/` (external CLI could not re-run shell; verified independently by Router in §2). | Keep reproducible commands / verification summary pointer in `REPORT.md`. |
| **P2-14** | `REPORT.md:109` | Untested follow-up `H_4 ⊗ Had.16.3` stated as `"the mathematically optimal successor"` without an experiment in `results.json`. | Label `H_4 ⊗ Had.16.3` explicitly as an untested follow-up hypothesis. |
| **P2-15** *(Downgraded ext. P1-4)* | `verify_bw16_had16.py:726,772,797` | Docstring `:726` states `"absmax / 7.5"` whereas `:772` computes `amax / 7.0` and `:797` clips at `7.5 * vol_root`. *(Router ablation confirmed headline `+0.87 dB` vs `INT4` is conservative: clamping to `7.0 * vol_root` increases `BW_16` to `22.309 dB` [`+0.907 dB`].)* | Update docstring `:726` to match `amax / 7.0` (`±7.5` Voronoi cell outer bound). |

---

## 5. External 57-Theorem Lean Audit Matrix Summary (`qwen` / `qwen4-max`)

All **`57 / 57`** public theorems in `BW16Hadamard.lean` were audited individually by `qwen4-max` (`BLIND_AUDIT_P387_BW16_HAD16_R1_QWEN.md:5-63`) and cross-checked live via `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`:
- **§1–2 (`#1–#16`, `H_4` / `H_16` / `Had.16.3`):** `16/16` **SOUND** (`H16_eq_kron_H4`, symmetry, left/right orthogonality, dyadic involutions, inner-product scaling, Parseval, `perturbed_H4_not_orthog` R5 control, `Had163` orthogonality & Parseval).
- **§3 (`#17–#33`, `±H_16 ↔ RM(1,4) ↔ GeoRefine`):** `17/17` **SOUND** (exact `(1-h)/2` roundtrips, `512`-entry natural-order bijections `H16_signedRows_biject_RM14`, `geoRefineMasks_eq_RM14`, `RM14_injective`, `RM14_xor_closed`, `RM14_weight_enumerator` `1/30/1` over `Fin 17`, `RM14_min_distance` `8`, `RM14_self_orthogonal`, `Had163_row9_not_in_RM14`).
- **§4 (`#34–#44`, Lattice Closures):** `11/11` **SOUND** (`LambdaA_RM14_{zero,neg,add}`, `BW16_{zero,neg,add,int_mul}`, `InBW16_iff_mod2_and_sum_mod4`, `LambdaA_RM24_{zero,add}`, `LambdaA_RM14_subset_RM24`; `P2-12` notes `LambdaA_RM24_neg` omitted).
- **§5 (`#45–#51`, Min-Norm & `SOP-23` Shell Collapse):** `7/7` **SOUND** (`LambdaA_RM14_normSq_mod4`, `LambdaA_RM14_nonzero_coset_normSq_ge_8`, `LambdaA_RM14_min_norm_sq` `4`, `LambdaA_RM14_minimal_eq_axes` `τ=32`, `BW16_strict_index2_sublattice`, `BW16_min_norm_sq` `8`, `LambdaA_RM24_min_norm_sq` `4`).
- **§6 (`#52–#54`, $Q_{16}$ Automorphism & Separation):** `3/3` **SOUND** (`H16_automorphism_BW16`, `H16_automorphism_BW16_involutive`, `H16_breaks_LambdaA_RM14`; `P2-12` docstring nuance).
- **§7 (`#55–#57`, Hermite $\gamma^{16}$ & Ratios):** `3/3` **SOUND** (`0` axioms `[]`, exact rational arithmetic; `P2-4` notes disconnection from lattice predicates).

---

## 6. Required Remediation Sequence Before R2 Sign-Off

1. Fix **`P1-4`**: Pin `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before `import numpy` in `verify_bw16_had16.py` so full 5-seed `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) passes `<= 100 MiB` out-of-the-box (`54–64 MiB`).
2. Fix **`P1-2` & `P1-5`**: Add fail-closed CVP membership, basis fixed-point, and brute-force optimality self-tests in `verify_bw16_had16.py`, and either add exact bounded shortest-vector / shell enumeration for `d_min_sq`/`kissing` or clearly mark `D16`/`E8xE8`/`DualTower` as classical inputs.
3. Fix **`P1-1` & `P1-3`**: Correct `23.338340 dB` → `23.337559 dB` in `REPORT.md:96`; ground `Selenite` `5.4103`/`5.4726` bpw Catch #2 in explicit upstream provenance (`PORTAL_386_389_REPORT.md` / receipt SHA) and downgrade unsupported `"proves ... diluted by 0.0002 bpw"` / `209.4 MB` prose.
4. Address `P2-1..P2-15` where clean (R5 table ranges, `1.85x`, `-0.0042 dB`, docstring/comment fixes, `LambdaA_RM24_neg`), regenerate `results.json` & `REPORT.md`, pass `lake build` + `leanchecker --fresh` + full 5-seed `3x -I` + `aletheia audit-check`, and re-audit in R2.
