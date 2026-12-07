# Blinded External Audit Report — `Foundation-0/wc-opti` Round 04 (`round_04_h4had16_bw16_nvfp4/`, R1)

- **Target:** `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/` (`Foundation-0/wc-opti` `main@f2e79f536443d2a2bd2cba33866b2535844c2feb`, plan ancestor `8d0bf72f3fe740e8dca297af866443afe7fc292f`, `isPrivate=true` verified via `gh repo view`, `0` diff lines against `experiments/round_01..03/`, strictly read-only on target repo) + supporting Round 04 runner (`infra/modal_round4_h200.py`), `experiments/INDEX.md`, `README.md`, and raw Modal dump (`$HOME/Projects/expedition/scratch/round4_modal_raw.json`, byte-identical to `results.json`).
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / strict `H4` non-Claude ML/quantization/kernel domain, CPU-only / `0` local GPU launches).
- **Timestamp (UTC):** `2026-12-03T17:58Z`
- **External Auditor Harness / Model Provenance:**
  - `commandcode` / `deepseek-v4-pro` invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --read-only --scope systems --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/r1 --prompt $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/ext_r1.log --receipt $HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R04_R1.md` (`commandcode` exited `rc=0` in `459.1s`, `durationMs=458,401`, `11` model turns / `33` read-only `read_file` invocations [`30` completed, `3` errored, `0` shell/write/edit calls], `stopReason=end_turn`, `usage={inputTokens: 1,060,561, cacheReadTokens: 916,352, outputTokens: 51,103}`; `ext_worker_run` exited `rc=4` solely because `--read-only` forbade writing `--receipt` directly, so final `finalText` was extracted cleanly from log; `prompt_bytes=9,646` `prompt_sha256=212fa54ccc560f074d436f28f5c96a52f836d8be0cb4c43fbd10824e91c8b680`, `raw_log_bytes=144,277,803` `raw_log_sha256=f831225088776b7034f6a0d8b2231fd081626ab38e1e6e15223f94e4d7d140a6`, extracted critique at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R04_R1.md` [`65` lines, `7,143 B`, `sha256:cc53c76ad9403de47182168b8cd6ecfefbf2e99a1b8985a40ee56916ab520c08`]; isolated `chmod -R a-w` snapshot verified unchanged post-run `POST_RUN_DIFF_RC=0`, strictly blinded prompt with `0` reviewer model/vendor/tier/CLI names).
- **Audit Verdict:** **`REVISE`** (`P0: 0 | P1: 3 | P2: 6`)
  - Blinded external CLI (`commandcode` / `deepseek-v4-pro`) returned **`VERDICT: REVISE`** (`COUNTS: P0=0 | P1=3 | P2=4`).
  - Independent router cross-checking confirmed **`0` `P0` defects** (byte-identical `modal_raw.json` <-> `results.json`, `0` diff lines on `PREREGISTRATION.md` since `8d0bf72f3fe7`, `0` diff lines on `round_01..03/`, sound algebraic/CVP/`Q_16`/`W_white`/`mxfp8`/NVML math, honest `3/7 PROMOTE` & `4/7 FALSIFIED`, `$0.2345 <= $2.50`, `185.946s <= 1500s`, `68/68` `aletheia mutate`, `3x -I` bit-identical parity, `0` weights, `0` leaks), **confirmed all `3` external `P1`s** (expanding `P1-3` to include `11` unchecked numeric columns across Tables `2..6` and Table `0`), **confirmed all `4` external `P2`s (`P2-1..4`)**, and **added `2` minor `P2` precision/verifier items (`P2-5`, `P2-6`)**.

---

## 1. Audited Target SHA-256 Manifest

| File (`$HOME/Projects/wc-opti/` or `scratch/`) | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `experiments/round_04_h4had16_bw16_nvfp4/PREREGISTRATION.md` | 92 | 13,372 | `22a2b6277b53763ffd06b03de176ed980fe64005bc0f940cea8c520f932ea26a` |
| `experiments/round_04_h4had16_bw16_nvfp4/REPORT.md` | 188 | 23,916 | `82c8cfc1842ae6be16e836c0db090d1875c9cfeadf275de096f29bd49435811a` |
| `experiments/round_04_h4had16_bw16_nvfp4/results.json` | 17,872 | 611,689 | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| `experiments/round_04_h4had16_bw16_nvfp4/verify.py` | 709 | 30,992 | `eddc4700e358c9ca787caabf988271e9f9484214349a91b41a1c1f4eb2c7a2cc` |
| `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py` | 432 | 24,861 | `2cf7935f215e7e3a57a58e1cb1f55910dbe4145b39465cbc4893da771992fbdb` |
| `infra/modal_round4_h200.py` | 2,568 | 139,128 | `fe20c8d9706d6209281a75dba842c284988f6595e4d10700b2312130de0eb747` |
| `experiments/INDEX.md` | 12 | — | `d4cc36fdb2a1e427c7a96e0e6247f74a1c5d104975b068364a7ad0a9ae90c07f` |
| `README.md` | 87 | — | `22885723c6fad32a4277152683783caedf579f8d96e54665ec8f1e1accc6f1a1` |
| `scratch/round4_modal_raw.json` (raw H200 JSON) | 17,872 | 611,689 | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| **Snapshot Isolation & Repo Diff:** `POST_RUN_DIFF_RC=0`, `round_01..03/` diff=`0` lines | — | — | `git status --short` clean (`f2e79f536443`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

All local checks ran read-only under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` with `0` local GPU launches:

- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `experiments/round_04_h4had16_bw16_nvfp4/verify.py`: **PASS (`3/3` BIT-IDENTICAL)** (`stdout_sha256=9f775d713d6f31a393062a72cda53b1222fe6ff7c53d2ae5118adcc3db07a93e`, `899 B`, `wall_s=0.0326..0.0341 s`, `peak_rss_mib=24.68..24.82`, `RC=0/0/0`).
  - `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py`: **PASS (`3/3` modes, both `/usr/bin/python3` and `.venvs/aletheia-gpu/bin/python3`)** (`Ran 10 tests ... OK`, `0.439..0.763 s`).
- **`aletheia mutate` (`verify.py`, `--work-root ... --test-cmd "python3 -I -B test_round4.py" --workers 4 --timeout 10 --max-mutants 0`):**
  - **PASS (`68/68`, `100.0%` kill rate, `0` survived, `null_mutant: passed`, `truncated: false`)** — note `M041` mutates the drifted `2e-2` threshold (`P1-1`).
- **`aletheia audit-check`:**
  - `experiments/round_04_h4had16_bw16_nvfp4 --scripts verify.py test_round4.py --safety-scan --include-host-hygiene --strict-ancestors --prereg-check --plan-commit 8d0bf72f3fe7 --data-commit f2e79f536443`: **PASS (`rc=0`, `0` findings, `r4_scripts_passed: 2/2`, `crlf=0`, `pycache=0`, `leak=0`, `safety=0`, `ancestor_permission=0`)**.
  - Full `$HOME/Projects/wc-opti --safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv`: **PASS (`rc=0`, `0` findings, `78` files, `38` py, `8` json, `2` lean)**.
- **Supporting Checks (`0` GPU):**
  - `infra/modal_round4_h200.py --cpu-selftest`: **PASS (`selftest_passed: true`, `wall_s=2.25 s`)**.
  - `scripts/check_submission_readiness.py --repo $HOME/Projects/wc-opti`: **PASS (`77` files, `1,630,157 B`, `0` errors)**.
  - Weight-file scan (`*.safetensors/*.pt/*.pth/*.bin/*.gguf/*.onnx`): **`0`** files.
  - Regression: `round_01..03` `verify.py` (`3/3 PASS`) + `pytest -q -p no:cacheprovider tests` (**`22 passed in 2.85s`**).
- **Independent Arithmetic Cross-Check (`results.json` <-> `PREREGISTRATION.md` <-> `REPORT.md`):**
  - Raw Modal JSON (`scratch/round4_modal_raw.json`) `cmp -s` vs `results.json` is byte-identical (`611,689 B`); `PREREGISTRATION.md` has `0` diff lines between `8d0bf72f3fe7` and `f2e79f536443`.
  - Spend `185.946 * 4.54 / 3600 = 0.234499 -> $0.2345 <= $2.50`; Arm A geomean `U_64/GSR-64` `(0.801309 * 0.910254 * 0.902591)^(1/3) = 0.869923 -> 0.8699x`, max `U_64/H16` `1.146758 -> 1.1468x`; Arm B gains `+0.053532` (`z=10.134`), `+0.064425` (`z=14.199`), `+0.824025`, `+0.862774`; Arm C cuts `-9.81%`/`-9.31%` (`14B`), `-36.21%`/`-35.59%` vs `Block-H16` (`-36.44%` vs `U_64`) on `31B`; Arm D `8/8` `mxfp8` row-0 `0.0`, `6/6` R5 caught, `K=1152` `2.280x` (`-59.58%` J/call), `24L` `37.473x` (`-97.43%` J/step, `239.926 tok/J`).

---

## 3. Executive Summary & Honest Scope Assessment (`N0`)

1. **Mathematical, Kernel, and Empirical Soundness (`0` P0s):** All `63` Arm A weight matrices, `32,768`×`2` Arm B `16`-blocks (`BW_16^int` Conway-Sloane `D_16` + 32-coset `RM(1,4)` CVP, `Q_16` automorphism, strided sampling `eval_arm_b_model`), `24` Arm C projections (`Σ^{1/4}` vs `Σ^{1/2}`), `8/8` `mxfp8` row-0 audits + `6/6` GPU R5 + `27/27` steady `20 Hz` NVML (`SteadyNvmlMonitor` trapezoidal integration with boundary rectangles), and `README.md` / `experiments/INDEX.md` summaries are arithmetically verified, honest (`3/7 PROMOTE`, `4/7 FALSIFIED`), and free of data mismatches or leaks.
2. **Blocking `P1` Findings (`3` Defects Requiring Remediation Before Final Sign-Off):**
   - **`P1-1` (`G3` FP32 Threshold Drift):** `PREREGISTRATION.md:81` specifies `max_abs_err <= 2e-2 BF16 / <= 1e-5 FP32`, whereas `infra/modal_round4_h200.py:2112`, `verify.py:493`, and `test_round4.py:283,326` relax `triton_vs_dense_f32_max_abs` to `<= 2e-2` — masking the fact that `results.json:44` (`0.015526`, produced by comparing BF16 Triton `y_triton` against FP32 `y_dense_f32` at `modal_round4_h200.py:1379-1388`) fails `<= 1e-5` by `~1,553x`, and `REPORT.md:25` omits this from `G3`'s falsification ledger.
   - **`P1-2` (`Arm B` Un-Rederivable `z` & `Q_16` Symmetry Scalars):** `results.json:13834-13995` omits raw per-block error/delta statistics (`32,768` blocks), so `verify_arm_b` (`verify.py:311-346`) cannot re-derive `paired_z_bw16_vs_rm14`, `max_block_rel_err_diff`, `mean_block_rel_err_diff`, or `broken_block_fraction_1e6` — trusting self-reported scalars verbatim in `G4`/`G5` (`verify.py:500-516`) while also skipping `clipped_4bit_comparison`, `max_q16_rms_diff`, and `sig_pow_orig`/`sig_pow_q16`.
   - **`P1-3` (`REPORT.md` Table Column & Prose Parity Gaps):** `verify_report_parity` (`verify.py:556-658`) skips **11 numeric columns across Tables `2..6`** (including `G1`-gated `cov_spectral_drift` cols `5,7,9` in Table `2` and `G5`-gated `|ΔSQNR|`/`Max |Δrel_err|`/`Mean |Δrel_err|` cols `4,5,6` in Table `4`, plus `GB/J`, `Out SQNR`, `Speedup`, `J`, `GB/s or tok/J`), skips Table `0`, and checks zero prose ranges — letting `P2-1` pass untouched.

---

## 4. Enumerated Findings

### `[P0]` Critical — None

Zero wrong math, zero kernel bugs, zero mismatched `modal_raw.json` vs `results.json` payloads, zero unlogged gate flips, and zero secret/host-path/weight leaks.

### `[P1]` Significant (`3` Defects)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P1-1** | `PREREGISTRATION.md:81`; `infra/modal_round4_h200.py:1379-1388,2112`; `verify.py:493`; `test_round4.py:283,326`; `results.json:44`; `REPORT.md:25,74` | **G3 FP32 parity threshold silently drifted from `<= 1e-5` to `<= 2e-2`.** `PREREGISTRATION.md:81` locks `<= 2e-2 BF16 / <= 1e-5 FP32`, but `modal_round4_h200.py:2112`, `verify.py:493`, and `test_round4.py:283,326` all enforce `triton_vs_dense_f32_max_abs <= 2e-2`. Furthermore, `modal_round4_h200.py:1379-1388` compares BF16 Triton output `y_triton` against FP32 dense `y_dense_f32`, yielding `0.015526` (`results.json:44`), which exceeds `1e-5` by `~1,553x`, yet `REPORT.md:25` logs only `0.8699x` speedup as `G3`'s falsification cause. | `G3` verifier/runner/tests enforce a `2,000x` relaxed FP32 parity threshold; a bundle with `f32 = 0.0155` would mark `G3` `PROMOTE` if speedup passed, and a preregistered sub-clause failure is unlogged in the `G3` ledger (`N0`). | Restore `<= 1e-5` in `verify.py:493`, `modal_round4_h200.py:2112`, and `test_round4.py:283,326`, and explicitly disclose in `REPORT.md:25,74` that `triton_vs_dense_f32_max_abs = 0.015526` (BF16 Triton vs FP32 dense; no FP32 Triton kernel benchmarked) independently falsifies `G3`'s FP32 parity clause. |
| **P1-2** | `results.json:13834-13995`; `verify.py:311-346,500-516`; `infra/modal_round4_h200.py:787-814,851-866` | **Arm B `paired_z` & `Q_16` symmetry metrics are un-rederivable trusted scalars.** `results.json` stores only summary scalars for `32,768` blocks (`paired_z_bw16_vs_rm14`, `max_block_rel_err_diff`, `mean_block_rel_err_diff`, `broken_block_fraction_1e6`) without raw per-block error/delta summaries (e.g., per-matrix/per-layer block statistics or `delta_rel_mse` sufficient statistics `sum_d, sum_d2`, plus `clipped_4bit_comparison`, `max_q16_rms_diff`, `sig_pow_orig/q16`). `verify_arm_b` checks only `abs_sqnr_diff_db`, membership counts, and SQNR differences, passing the remaining `4` `G4`/`G5` scalars verbatim into `rederive_kill_gates`. | `verify.py` cannot detect tampered or mismatched `z`-scores or broken-block fractions driving `G4`/`G5` `PROMOTE` verdicts from the persisted JSON bundle alone. | Persist deterministic per-group/per-block summary moments (or exact compressed block error deltas + `delta_mean`/`delta_std` sufficient stats) or validate deterministic Arm B sub-checks (`clipped_4bit_comparison`, `max_q16_rms_diff <= 1e-12`, `sig_pow_orig == sig_pow_q16`, `z16_scalar` bounds) in `verify_arm_b`. |
| **P1-3** | `verify.py:556-658`; `REPORT.md:9-188` | **`verify_report_parity` skips `11` table columns, Table `0`, and all `REPORT.md` prose claims.** `verify_report_parity` omits Table `0` (`Environment/Spend`), Table `2` cols `5,7,9` (`cov_spectral_drift`, gated by `G1`), Table `3` col `6` (`GB/J`), Table `4` cols `4,5,6` (`|ΔSQNR|`, `Max |Δrel_err|`, `Mean |Δrel_err|`, gated by `G5`), Table `5` cols `3,5` (`Out SQNR`), Table `6` cols `2,4,6` (`Speedup`, `Energy J`, `GB/s or tok/J`), and checks zero headline prose numbers/ranges — allowing `P2-1` to pass `verify.py` undetected. | Numeric corruption in `11` reported table columns (including `G1`/`G5`-gated metrics) or prose claims in `REPORT.md` escapes verification with `RC=0`. | Assert every numeric cell across Tables `0..6` in `verify_report_parity` and add exact cross-checks/regex assertions for headline `REPORT.md` prose ranges and percentages. |

### `[P2]` Minor / Precision / Hygiene Polish (`6` Items)

1. **`P2-1` — `REPORT.md` prose `NVFP4_g16` loss range is factually wrong (`REPORT.md:23,38`):** `REPORT.md:38` states `"every rotation (Block-H4 through GSR-64) loses -0.044 to -0.093 dB to unrotated Identity"` (and `REPORT.md:23` cites `-0.047..-0.093 dB` for all rotations incl. `GSR-64`), whereas Table `2` (`REPORT.md:44-70`) and `results.json` show losses from **`-0.0418 dB`** (`qwen3_14b` `block_h4`: `20.4504 - 20.4921`) to **`-0.1079 dB`** (`gemma4_26b_a4b` `block_h16`: `20.4101 - 20.5181`; `had163`: `-0.1070 dB`). Correct both ranges to `-0.042..-0.108 dB` (and `-0.048..-0.093 dB` when referring solely to `U_64`).
2. **`P2-2` — `arm_d.post_teardown_alloc_bytes` (`700.6 MiB`) vs `meta.final_gpu_alloc_bytes` (`32.0 MiB`) unchecked/undocumented (`results.json:27,17855`; `REPORT.md:17`; `verify.py:389-458`):** `arm_d.post_teardown_alloc_bytes` is `734,659,072` (`700.6 MiB`) while `meta.final_gpu_alloc_bytes` drops to `33,554,944` (`32.0 MiB`) once `run_arm_d_mxfp8_and_steady_nvml` returns and local references clear. `verify_arm_d` does not check `post_teardown_alloc_bytes`, and `REPORT.md:17` cites only `32.0 MiB`. Document or explicitly delete intermediate Arm D closures/tensors before measuring `post_teardown_alloc_bytes`, and verify in `verify.py`.
3. **`P2-3` — Arm C token counts (`2048`/`1024`) & Arm A `bf16_mid_q_proj_roundtrip` unchecked (`verify.py:217-309,349-387`; `results.json:14012-14013`; `REPORT.md:37`):** `verify_arm_c` checks `cal_prompt_count == 16`, `test_prompt_count == 8`, and differing prompt SHA-256s, but omits `n_cal_tokens == 2048` / `n_test_tokens == 1024` and structural prompt disjointness; `verify_arm_a` omits `bf16_mid_q_proj_roundtrip` (`1.93x` ratio at `REPORT.md:37`).
4. **`P2-4` — Inconsistent `"Effective GB/s"` accounting between Arm A & Arm D (`infra/modal_round4_h200.py:1410,1575-1576`; `REPORT.md:77,169`):** Arm A kernels compute `rw_bytes = M * K * 4` (read+write, `4 B/elem`), while Arm D `mxfp8` dequant computes `out_bytes = E * O * I * 2` (BF16 write-only `2 B/elem`, excluding packed FP8 + scale reads), yet both appear under `GB/s`. Clarify `"output GB/s"` vs `"R+W GB/s"`.
5. **`P2-5` — Minor `verify.py` hardening (`verify.py:73-82,481-536`):** `_parse_float_finite` rejects `1e-999` underflow and non-finite literals, but does not reject negative zero (`-0.0`); additionally, standalone `rederive_kill_gates` (`verify.py:481-536`) omits `u64_shuffled_null` finiteness (`G2`), `all_finite` / `bf16 <= 2e-2` (`G3`), and row-0 / R5 / NVML checks (`G7`) which are enforced separately inside `verify_arm_a`/`verify_arm_d` under `verify_bundle`.
6. **`P2-6` — `REPORT.md:164` omits `"first 8 experts"` qualifier on `audit_nvfp4_bank_row0` (`PREREGISTRATION.md:68`; `infra/modal_round4_h200.py:1494-1505`):** `PREREGISTRATION.md:68` accurately specifies `"first 8 experts vs exact CPU ref + full 128-expert GPU torch.equal"`, whereas `REPORT.md:164` states `"All 8 mxfp8 banks (..., 128 experts each) pass audit_nvfp4_bank_row0(...)"` without explicitly noting `[:8]` on the CPU ref slice alongside `"full 128-expert GPU torch.equal"`.

---

## 5. Verification Matrix & Required R2 Remediations

| Area | Status | Evidence Summary |
|---|---|---|
| **Parity (`modal_raw.json` <-> `results.json` <-> `PREREG`)** | **PASS** | `cmp -s` `round4_modal_raw.json == results.json` (`611,689 B`); `PREREGISTRATION.md` `0` diff since `8d0bf72f3fe7`; `round_01..03/` `0` diff lines. |
| **`verify.py` & `test_round4.py` (`R5`, JSON, `3x -I`, `mutate`)** | **REVISE (`P1-1..3`, `P2-3,5`)** | `3x -I` bit-identical (`9f775d713d6f...`), `10/10` unit tests, `68/68` (`100%`) `mutate`, `audit-check` `0` findings (`r4=2/2`), strict JSON sound (`P2-5` `-0.0` minor); **blocked** on `P1-1` (`G3` `2e-2` drift), `P1-2` (`Arm B` un-rederived `z`/symmetry scalars), `P1-3` (`11` unchecked table cols + Table `0` + prose). |
| **Arm A (Algebra, Quantizers, H200 Triton)** | **PASS (`P1-1` gate threshold)** | `H_4`, `Had.16.3`, `U_64`, `U_64^T` vs `U_64` R5 (`-20 dB`), `GSR-64` QR, `NVFP4`/`INT4` scaling, `triton_kron_rot_bf16` (`3,033.3 GB/s`, `0.8699x`), `0.0` BF16 ortho all verified; `P1-1` (`triton_vs_dense_f32_max_abs = 0.015526 > 1e-5`) needs restoring/logging. |
| **Arm B (`BW_16^int` CVP, `Q_16`, `paired_z`)** | **PASS (Math) / GAP (`P1-2`)** | `_cvp_d16_torch_f64` Conway-Sloane flips, 32-coset `RM(1,4)` search, lattice membership (`100%`), `vol^{1/16}` rate matching, strided sampling, and `Q_16` invariance (`0.000 dB`, `0%` vs `66.86%/67.45%`) are mathematically sound; raw block summaries un-rederivable in `verify.py` (`P1-2`). |
| **Arm C (`W_white`, Disjoint Prompts, `BOS=2`)** | **PASS (`P2-3` minor)** | `Σ^{1/4}` vs `Σ^{1/2}` & `diag_half` implementation, exact inverse, disjoint `_CAL_TOPICS`/`_TEST_TOPICS` hashes, `BOS=2` on `31B`, and `G6` `+0.00020` falsification all verified. |
| **Arm D (`mxfp8` Row-0, R5, `K=1152`, `24L` Steady NVML)** | **PASS (`P2-2,4,6` minor)** | `8/8` `mxfp8` audits, `6/6` live GPU R5 faults, `K=1152` `2.280x` (`0` warnings, `Δ=0.0`), `24L` fresh independent caches (`37.473x`, `239.926 tok/J`), and `27/27` steady `20 Hz` NVML (`n=40..55`, trapezoidal + boundary integration) all verified. |
| **Report Scope & Disclosures (`REPORT.md`, `README`, `INDEX`)** | **REVISE (`P1-1`, `P1-3`, `P2-1,6`)** | Honest `3/7 PROMOTE` / `4/7 FALSIFIED` & `N0`; fix `P1-1` `G3` FP32 ledger note, `P2-1` `-0.042..-0.108 dB` range, and `P2-6` `[:8]` qualifier. |

**Required Before R2 Sign-Off (`PASS`):** Remediate **`P1-1`** (restore `<= 1e-5` FP32 threshold in `verify.py:493`, `modal_round4_h200.py:2112`, `test_round4.py:283,326` + log `0.015526` FP32 clause fail in `REPORT.md:25`), **`P1-2`** (make Arm B `paired_z`/symmetry checks verifiable or tighten Arm B verification across `clipped_4bit_comparison`/`max_q16_rms_diff`/`sig_pow`/`z16_scalar` + sufficient stats), and **`P1-3`** (verify all columns of Tables `0..6` + prose claims in `verify_report_parity`), plus clean **`P2-1..P2-6`** without altering frozen GPU payloads, then re-run `3x -I`, `aletheia mutate`, and `aletheia audit-check`.
