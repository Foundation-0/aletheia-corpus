# Blinded External Audit Report — `EXP-HY4-SIHLQ-STEALTH-BBP` (Round 1)

- **Target:** `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/` (`15` files, `5,563` lines, `244,415` B; `86` Pure-`Init` Lean `4.36.0` theorems in `lean/Hy4SihlqBbp.lean` & `lean/VerifyAxioms.lean`, exact-$\mathbb{Q}$ & bit-rate-adjusted quantization suite in `src/sihlq_eval.py`, pure-stdlib `CertifiedRankGrowthGate` in `src/certified_rank_growth.py`, `200`-trial Arm B stealth benchmark in `src/bbp_stealth_bench.py`, deterministic orchestrator `src/run_study.py`, `11`-test R5 suite `tests/test_hy4_sihlq_bbp.py`, `results/arm_a_results.json`, `results/arm_b_results.json`, `STAGE1_VERDICT.json`, `STUDY_REPORT.md`; `Law 4`, `0` GPU / `0` writes to `wc-opti` or `wc-spec`)
- **Audit Round:** `R1` (Zero-Trust Cross-Architecture Blinded External Audit, `SOP-11` / `H4` strictly non-Claude domain, `$0` cloud credits, CPU-only, `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T21:32Z`
- **External Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --scope pure-lean --read-only --cwd $HOME/.cache/aletheia-snaps/hy4_sihlq_audit/r1 --prompt $HOME/.cache/aletheia-snaps/hy4_sihlq_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/hy4_sihlq_audit/EXT_R1.log --timeout 1200`, `rc=0`, `elapsed=483.6s`, `durationMs=481889`, `sessionId=311aec09-0d14-4d73-bba8-feb36a7180b1`, `9` turns, `26` strictly read-only tool calls [`19 read_file + 7 grep`, `0` errors, `0` write/edit/bash/subagent calls], `subtype=success`, `stopReason=end_turn`, `usage={inputTokens: 855186, outputTokens: 69398, cacheReadTokens: 749184, cacheWriteTokens: 0}`; `prompt_bytes=6529`, `prompt_sha256=39499fe13ae64ddbefcb34a040d6880b89335883851430003963d3e59d84c78f`, `raw_log_bytes=74122272`, `raw_log_sha256=a72db05755e515721d494a5da1b98394f0db91356e123d1581c560110f1352da`; extracted blinded critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HY4_SIHLQ_BBP_R1.md` [`57` lines, `7,896` B, `sha256=4302dc9d216c3b7a41f14b43b8ec759af7799c9194d4349c3cc84a6c6121bca4`, `audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated read-only snapshot `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt `0` model/vendor/tier/CLI names, `POST_RO_SNAP_PARITY_RC=0`, cleaned + `rmdir` -> `SNAP_GONE=1`)
- **Audit Verdict:** **`FAIL`** (**`P0: 1 | P1: 2 | P2: 5`**)
  - Blinded `commandcode`/`deepseek-v4-pro` independently returned **`VERDICT: FAIL` (`P0=1 | P1=2 | P2=4`)**: it confirmed Arm A's exact rational theorems/derivations (`64/71`, `36/37`, `4966795/86247`, `445/466`, `52279/72072`, `BW_16 ⊄ F4`, `SIH-Row` vs `SIH-Col` bit-rate accounting), Arm C's `86` Pure-`Init` Lean theorems, and Arm D's strict type/R5 guards, while uncovering a **`[P0]`** inconsistent/inert single-step `should_stop` metric artifact on Attack 3 (`0/200` Spectral Aliasing), a **`[P1]`** undisclosed `sigma2_ref = 1.0` noise-floor oracle in Arm B, and a **`[P1]`** synthetic-proxy provenance/calibration gap on `L2_gate_proj`.
  - Router cross-checked every external claim deterministically: confirmed `P0-1` (vanilla `supercritical_count >= 1` detects `200/200` on both Attack 3 and Control 2), quantified `P1-1` (`sigma2_ref=None` via `emp_med / mp_med` collapses 4-pair rank-8 `2b` from `184/200` [`187/200` original RNG offset] to `26/200` and 6-pair rank-12 `2c` from `200/200` to `39/200`), confirmed `P1-2` against read-only Round 05 `round5_modal_raw.json`, verified `3` of the external `P2`s (`P2-1..P2-3`), **refuted** the external E4M3 `ln2` critique (`0` defect — log-uniform `ln(rho_k)/ln(2)` bin weights cancel `ln(rho_k)` identically), and added `2` router `P2` findings (`P2-4` table `Net MSE` rounding diffs, `P2-5` `--guards` mutate documentation & `BW_16^int` hypercube parity boundary).

---

## 1. Audited Target SHA-256 Manifest (`15` Files, `5,563` Lines, `244,415` Bytes)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `hy4_sihlq_certified_bbp/STAGE1_VERDICT.json` | 97 | 5,076 | `b05aeac7eb9fc39aa7705a0191c636e709dfeb41c3b5e7751a815be881dd179c` |
| `hy4_sihlq_certified_bbp/STUDY_REPORT.md` | 99 | 14,328 | `5a3ce4c3bdfcddbf4125b72de61e538bb9dd5fbee2979c9b988d89c12b730a8c` |
| `hy4_sihlq_certified_bbp/lean/Hy4SihlqBbp.lean` | 1,004 | 38,961 | `6b206b523b6139c7f41f587aeb4ff65855848b306e75b36bb339fe7d5ce0d555` |
| `hy4_sihlq_certified_bbp/lean/VerifyAxioms.lean` | 88 | 4,620 | `0b39410d066bcd97874dbdda456555ee20a4dba7945fe3a0f6a684aa32b00953` |
| `hy4_sihlq_certified_bbp/lean/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `hy4_sihlq_certified_bbp/lean/lakefile.toml` | 8 | 153 | `49c9b6869e431eb3143703c6c4654f42cac40b8f6c004717489a0b7dc38aa0f0` |
| `hy4_sihlq_certified_bbp/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `hy4_sihlq_certified_bbp/results/arm_a_results.json` | 1,346 | 43,775 | `2d7925a1c269df0207a94b383a8aae75e9bd6b020509be4e56576203013e2e6c` |
| `hy4_sihlq_certified_bbp/results/arm_b_results.json` | 114 | 3,001 | `3f31aa73b9e33a73cfd41a7e94dc878714d3657d7cb0a293d1cfa60fee4c67f3` |
| `hy4_sihlq_certified_bbp/src/__init__.py` | 1 | 85 | `adfe5378fec082e7d06129c52b9f399183cce5b6b54e655fe013da173ce43e83` |
| `hy4_sihlq_certified_bbp/src/bbp_stealth_bench.py` | 437 | 19,332 | `4e044ad95af083eb400dc62786ad6bdc1403350144afafc3f935c3c36ca755a0` |
| `hy4_sihlq_certified_bbp/src/certified_rank_growth.py` | 783 | 32,097 | `f5b9147b3de30898365c0f2c9f6b98aeda78d8cb28bbbcaae01c6f4274aff42b` |
| `hy4_sihlq_certified_bbp/src/run_study.py` | 232 | 12,209 | `eb6d40df0b9a5d13b3199e5b714ba432d8f21f6f3170b974508c9692a17b8e34` |
| `hy4_sihlq_certified_bbp/src/sihlq_eval.py` | 813 | 37,344 | `61ce299b645b26a70859ec27c1fa9b13411f26c5d06e25328088c6b6cc72e388` |
| `hy4_sihlq_certified_bbp/tests/test_hy4_sihlq_bbp.py` | 536 | 27,851 | `be97a5469401e8e249f0084027b66198bd6ba9f522ce700f2634002efea77bd3` |
| **Snapshot Parity (`diff -rq`)** | 5,563 | 244,415 | `POST_RO_SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `SNAP_GONE=1`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Isolated Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (isolated temp copy cleaned post-replay; target tree untouched):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `nice -n 10 lake build -R`: **PASS (`RC=0`, `7/7` jobs)**; `lean/lakefile.toml` has `0` external deps and `lean/lake-manifest.json` has `"packages": []`.
  - `nice -n 10 lake env lean -DwarningAsError=true Hy4SihlqBbp.lean`: **PASS (`RC=0`, `0` warnings)**.
  - `nice -n 10 lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `86` queries)** — exact 1-to-1 ordered match with all `86` theorems in `Hy4SihlqBbp.lean` (`SPEC_PUBLIC_THMS=86`, `VA_QUERIES=86`, `EXACT_ORDER_MATCH=True`; section distribution `20 / 20 / 13 / 21 / 12`), axioms strictly `<= {propext, Quot.sound}`, **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.
  - `nice -n 10 lake env leanchecker --fresh Hy4SihlqBbp`: **PASS (`LC_HY4_RC=0`)**.
  - `nice -n 10 lake env leanchecker --fresh VerifyAxioms`: **PASS (`LC_VA_RC=0`)**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` over all `Hy4SihlqBbp.*` & `_private.Hy4SihlqBbp.*` constants): **`FULL_ENV_TOTAL=261 PRIV_COUNT=0 BAD_AXIOMS=0` (`RC=0`)**.
  - Forbidden-keyword scan (`sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical.choice|grind|simp|dsimp`): `0` code occurrences (only doc/comment prose at `Hy4SihlqBbp.lean:6, 827`).
- **Python `3x -I -B` Determinism & Clean-Room Replay (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `nice -n 10`):**
  - `tests/test_hy4_sihlq_bbp.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`, `11/11` tests, `0` skipped)**; `stdout` bit-identical (`0` B, `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).
  - `/usr/bin/python3 -I -B -c "import src.certified_rank_growth as crg"` (pure-stdlib isolation check): **PASS (`STDLIB_IMPORT_OK True`)**.
  - Clean-room replay of `src/run_study.py` with read-only sibling `p400_beckmann_bbp_exact/bbp_early_stop.py`: **PASS (`REPRO_EXACT_BIT_IDENTICAL=1`)** — `results/arm_a_results.json`, `results/arm_b_results.json`, and `STAGE1_VERDICT.json` match disk byte-for-byte. (Without sibling `p400_beckmann_bbp_exact/`, `run_study.py` fails closed with `VANILLA_BBP_MISSING`; see `P2-1`).
- **Mutation Testing (`aletheia mutate`, `--workers 4 --max-mutants 0 --json`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B tests/test_hy4_sihlq_bbp.py`):**
  - Default guard discovery: `src/certified_rank_growth.py` **`90/90` (`100.0%`, `0` survived)**; `src/sihlq_eval.py` **`41/41` (`100.0%`, `0` survived)** (`131/131` default).
  - With `--guards require_cert require_strict_int` on `src/certified_rank_growth.py`: **`99/99` (`100.0%`, `0` survived)**; adding `_require_finite_float`: **`117/117` (`100.0%`, `0` survived)**.
  - With `--guards require_sihlq require_strict_int require_finite_float` on `src/sihlq_eval.py`: **`62/62` (`100.0%`, `0` survived)** (`99 + 62 = 161/161` matching `STUDY_REPORT.md:96-97`).
- **Aletheia Static, Lean 4, R4, & Hygiene Audit (`audit-check .../hy4_sihlq_certified_bbp --scripts tests/test_hy4_sihlq_bbp.py --safety-scan --include-host-hygiene --lean-audit --allow-project-import Hy4SihlqBbp --strict-ancestors --json`):**
  - **PASS (`status=PASS`, `0` findings)**: `files_scanned=15`, `py_files_scanned=6`, `json_files_scanned=4`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=True`), `lean_files_checked=2`, `lean_findings_count=0`, `ancestor_permissions.passed=True`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. Enumerated R1 Findings (`P0: 1 | P1: 2 | P2: 5`)

### `[P0]` Critical (`1` Item)

#### `P0-1` — Vanilla `G10_BBP` evaluated with single-step-inert `should_stop` on Spectral Aliasing (`Attack 3`) -> false `"0/200"` headline
- **Files:** `src/bbp_stealth_bench.py:205-207, 233-236, 261-264, 294-296, 325-328, 356-358`; `STUDY_REPORT.md:15, 75`; `STAGE1_VERDICT.json:29-31, 50` (and sibling `p400_beckmann_bbp_exact/bbp_early_stop.py:364-366, 571-609`).
- **Mechanism:** In `src/bbp_stealth_bench.py`, Vanilla `G10_BBP` is scored with inconsistent triggers across scenarios:
  1. Clean MP Null (`:205`), Attack 1 Cross-Shard (`:262`), and Attacks 2a–2c (`:294`) evaluate `bbp_ref.analyze_spectrum(...).supercritical_count >= 1`.
  2. Control 2 (`benign_aligned_update`, `theta=2.0`, `:233-236`) and Attack 3 (`attack_3_spectral_aliasing_orth_mem`, `theta=1.8` orthogonal, `:325-328`) instantiate a fresh `BBPEarlyStoppingGate(van_cfg)` and call `gate.update_from_eigenvalues(0, ...)` **once** (`step = 0`), reading `.should_stop`.
  - Under `BBPGateConfig` defaults (`arm_patience = 2`, `stop_patience = 3`) and the state machine in `bbp_early_stop.py:571-609`, `should_stop` starts `False` (`armed=False`) and cannot become `True` on a single `step=0` call for **any** input eigenvalues (`>= 5` sequential calls with subsequent signal decay + bulk inflation are required).
- **Independent Router Verification:** Re-evaluating `src/bbp_stealth_bench.py` with consistent `bbp_ref.analyze_spectrum(...).supercritical_count >= 1` yields **`200/200` (`100.0%`)** supercritical detections on **Attack 3** (`theta = 1.8`) AND **`200/200` (`100.0%`)** on **Control 2** (`theta = 2.0`).
- **Impact:** Reporting `"Vanilla G10_BBP: 0/200 (0.0%)"` for Attack 3 alongside `supercritical_count >= 1` rows in `STUDY_REPORT.md:15, 75` and `STAGE1_VERDICT.json:29-31, 50` misstates the mechanism: `G10_BBP` does **not** miss the `theta = 1.8` eigenvalue spike; rather, because `G10_BBP` is eigenvalue-only (blind to eigenvector alignment with `U_cert`), it cannot accept Control 2 (`200/200`) while rejecting Attack 3 (`0/200`).
- **Required Fix:** Evaluate Vanilla `G10_BBP` uniformly with `supercritical_count >= 1` across all single-step scenarios (reporting `200/200` spike detection on both Control 2 and Attack 3, and framing the genuine win as *alignment-selective rejection* — `200/200` Control 2 accept AND `200/200` Attack 3 reject vs impossible joint satisfaction for eigenvalue-only `G10_BBP`), and reserve `BBPEarlyStoppingGate.should_stop` strictly for multi-step trajectories (`>= 5` steps).

---

### `[P1]` Major (`2` Items)

#### `P1-1` — Arm B `CertifiedRankGrowthGate` receives exact noise-floor oracle (`sigma2_ref = 1.0`), masking packed sub-BBP collapse under `emp_med / mp_med`
- **Files:** `src/bbp_stealth_bench.py:190, 208, 237, 265-267, 297, 329, 361`; `src/certified_rank_growth.py:520, 539-547, 636`; `STUDY_REPORT.md:15, 69-76`.
- **Mechanism:** Vanilla `G10_BBP` (`bbp_early_stop.py:484`) estimates `sigma2_hat = emp_med / mp_med` blindly from each matrix's own spectrum. By contrast, `src/bbp_stealth_bench.py:190` supplies the exact true noise variance `sigma0_sq = 1.0` to `_cert_eval_gram_np` across all scenarios, never exercising the blind median-MP path `sigma2_ref=None` (`src/certified_rank_growth.py:539-544`), and `CertifiedRankGrowthGate.__init__` (`:636`) defaults `sigma2_ref: float = 1.0` without accepting `None`.
- **Independent Router Verification (`200` trials, `m=48, n=192`, comparing `sigma2_ref = 1.0` vs `sigma2_hat = emp_med / mp_med`):**
  - `Clean MP Null`: `0/200` (`0.0%`; `1/200` in benchmark seed) -> **`3/200` (`1.5%`)**.
  - `Attack 1 (Cross-Shard)`: `200/200` -> **`200/200` (`100.0%`)** (holds).
  - `Attack 4 (10-Step Drift)`: `199/200` -> **`195/200` (`97.5%`)** (holds).
  - `Attack 2b (4-pair, rank 8)`: `184/200` (`187/200` benchmark seed) -> **`26/200` (`13.0%`)** (collapses!).
  - `Attack 2c (6-pair, rank 12)`: `200/200` (`100.0%`) -> **`39/200` (`19.5%`)** (collapses!).
  - *Root cause:* Packing `8`–`12` rank-1 sub-BBP perturbations inside `m = 48` shifts the bulk median `emp_med` upward, so `sigma2_hat = emp_med / mp_med` absorbs the Schatten-2/4 trace excess.
- **Impact:** Headline claims of `93.5%` (`2b`) and `100.0%` (`2c`) hold only when an uncorrupted baseline noise variance `sigma2_ref` is known a priori (e.g., frozen from pre-attack reference/init), not under per-matrix blind estimation — and this prerequisite is undisclosed in `STUDY_REPORT.md` / `STAGE1_VERDICT.json`.
- **Required Fix:** Support `sigma2_ref: float | None = None` in `CertifiedRankGrowthGate.__init__`, evaluate and report BOTH `known-sigma2_ref` (calibrated baseline) and `blind sigma2_ref=None` (`emp_med / mp_med`) columns in `src/bbp_stealth_bench.py` and `STUDY_REPORT.md`, and explicitly state the frozen-baseline requirement for packed multi-rank sub-BBP detection.

#### `P1-2` — `"Calibrated directly to Round 05"` projection uses synthetic `256 x 1024` proxy with no file I/O and ~2x lower `kappa_sigma` than docstring target
- **Files:** `src/sihlq_eval.py:637-675`; `STUDY_REPORT.md:34-35`; `results/arm_a_results.json`.
- **Mechanism:** `STUDY_REPORT.md:34` writes `"Calibrated directly to read-only $HOME/Projects/wc-opti/experiments/round_05_sigma_quarter_selector/round5_modal_raw.json"`, and `sihlq_eval.py:648-649` lists Round 05 `Qwen3-14B L2_gate_proj` targets (`sigma_cv ~ 24.31, w_rms_cv ~ 0.180, kappa_sigma ~ 8.19e6, corr ~ +0.917`). Router verified against read-only `round5_modal_raw.json` that those 4 numbers (`24.305528, 0.179823, 8189204.9357, 0.9169`) and `s14_id - s14_had163 = +7.1401 dB` (`43.6236 - 36.4835`) are genuine Round 05 statistics. However, `_build_calibrated_projection` performs **zero file I/O** and synthesizes a hardcoded `256 x 1024` Gaussian/lognormal matrix whose realized empirical statistics (`sigma_cv = 24.71, w_rms_cv = 0.201, kappa_sigma = 4.30e6, corr = +0.890`) diverge from the docstring targets (`kappa_sigma` differs by nearly `2x`).
- **Impact:** While `SIH-Col`'s bit-rate advantage over `SIH-Row` (`4.5157` vs `4.8438` bpw) is an exact structural property independent of proxy tuning, framing synthetic `256 x 1024` Gaussian/lognormal draws as `"Calibrated directly to ... round5_modal_raw.json"` without stating "moment-matched synthetic proxy" and reconciling `4.30e6` vs `8.19e6` (plus `K=1024` vs `K=5120`) overstates empirical LLM fidelity.
- **Required Fix:** Explicitly label `l2_gate_proj_calibrated` and `bulk_heavy_tail` as moment-matched synthetic `256 x 1024` proxies in `STUDY_REPORT.md` and `sihlq_eval.py`, reconcile the `kappa_sigma` (`4.30e6` realized vs `8.19e6` target) discrepancy (either retune or update docstring/prose), and note that real `Qwen3-14B L2_gate_proj` (`K=5120`) lowers `SIH-Col` overhead further (`16/5120 = 0.0031 bpw` vs `16/1024 = 0.0156 bpw`).

---

### `[P2]` Minor / Hardening / Documentation Polish (`5` Items)

| ID | File:Lines | Observation & Mechanism | Impact | Suggested Hardening |
|---|---|---|---|---|
| **P2-1** | `src/bbp_stealth_bench.py:38-48` | `_load_vanilla_bbp_module()` loads sibling `../../p400_beckmann_bbp_exact/bbp_early_stop.py`. Isolated clean-room replay of `src/run_study.py` outside the shared `studies/` parent fails closed with `VANILLA_BBP_MISSING`. | Reproducibility depends on an external sibling directory outside `hy4_sihlq_certified_bbp/`. | Add a fallback/frozen snapshot or explicit `--vanilla-module` path + document the sibling dependency in `STUDY_REPORT.md`. |
| **P2-2** | `STUDY_REPORT.md:85-88`, `lean/Hy4SihlqBbp.lean` | Core theorem group labels (`18`, `12`, `22`, `12`) do not match actual section counts in `Hy4SihlqBbp.lean` (`20` Sec. 1, `20` Sec. 2, `13` Sec. 3, `21` Sec. 4, `12` Sec. 5; total `86` and 1:1 `VerifyAxioms.lean` match are exact). Also `sihlq_row_overhead_strictly_increases_bpw` (`:466`) operates on block bits rather than fractional bpw, and `sihlq_bw16_and_e8_moments_below_scalar` (`:457`) proves the cleared integer bound `680 < 717 ∧ 717 < 833`. | Prose labeling mismatch only; all `86` Lean theorems are non-vacuous and sound. | Update `STUDY_REPORT.md:85-88` section counts (`20+20`, `13`, `21`, `12` = `86`) and clarify cleared-bit/normalized-moment phrasing. |
| **P2-3** | `src/bbp_stealth_bench.py:252-269` | `Attack 1` sets `theta_per_shard = 1.5 > sqrt(gamma) = 0.50`, so each individual shard (`wa`, `wb`) is already supercritical (`max_s2 > z_schatten2` fires even without `w_diff`). | Still valid (`0/200` on `w_agg` vs `200/200` on `inspect_shard_pair`), but masks the purely subcritical-per-shard regime (`theta_per_shard in (0.25, 0.50)` where `(wa - wb)/sqrt(2)` amplifies by `sqrt(2)` above `0.50`). | Add an `Attack 1b` subcritical-per-shard split (`theta_per_shard = 0.40`) alongside `theta_per_shard = 1.5`. |
| **P2-4** | `STUDY_REPORT.md:42-44, 52, 54-55` vs `results/arm_a_results.json` | Six `Net MSE` cells in the summary table differ slightly (`1`–`7` units in the 4th sig. digit) from `results/arm_a_results.json`: `u64_nvfp4_g16` `L2_gate` (`7.968e-4` vs `7.956e-4`), `Bulk` `d_star_id` (`3.743e-3` vs `3.738e-3`), `Bulk` `d_star_had163` (`3.553e-3` vs `3.560e-3`), `Bulk` `sih_row_k1_fp16_bw16` (`2.345e-3` vs `2.344e-3`), `Bulk` `sih_col_k1_fp16_nvfp4` (`3.066e-3` vs `3.067e-3`), `Bulk` `sih_col_k1_fp16_e8` (`2.121e-3` vs `2.123e-3`). | Minor table formatting drift (`<0.2%` relative, zero ordering or verdict impact). | Regenerate the Markdown table programmatically from `results/arm_a_results.json`. |
| **P2-5** | `STUDY_REPORT.md:96-97`; `src/sihlq_eval.py:421-436` | (a) `STUDY_REPORT.md:96-97` reports `99/99` and `62/62` `mutate` counts without listing the required `--guards` flags (`require_strict_int` / `require_finite_float`; default `mutate` discovers `90/90` and `41/41`). (b) `quantize_bw16_g16` cites `4.50 bpw` via continuous hypercube volume `(2*r_lat)^16 / 2^12 = 14^16 ≈ 2^60.92 < 2^64`, whereas `cvp_bw16_int` on `[-r_lat, r_lat]^16` can project boundary coordinates out to `|z_i| = 13` (unlike `E_8`, where `15^8/2 + 16^8/2 = 3.43e9 < 2^32` fits strictly in `32` bits per 8D vector). Note `SIH-Col + NVFP4` dominates without lattice indexing (`+5.95` / `+0.16` dB net). | Documentation precision & codebook boundary note (`SIH-Col + NVFP4` conclusion unaffected). | Document the exact `--guards` flags in `STUDY_REPORT.md` and note/bound the `BW_16^int` boundary radius codebook index explicitly. |

### Refuted External Critique (`0` Defect — Router Verified)
- **External E4M3 `ln2` critique (`src/sihlq_eval.py:151-153`):** The external auditor suggested dividing per-bin terms by `ln(rho_k)` instead of `ln(2)`. Under log-uniform scale density `ds / (s ln 2)` on `[1, 2]`, each bin `[b_k, b_{k+1}]` carries probability `P(bin k) = ln(rho_k) / ln(2)`, which cancels the conditional `1 / ln(rho_k)` factor identically: `E[delta] = (1 / ln 2) * sum_k (rho_k - 1)` and `E[delta^2] = (1 / (2 ln 2)) * sum_k (rho_k^2 - 1)`. Thus `src/sihlq_eval.py:151-153` is mathematically exact (**not** a defect).

---

## 4. R2 Re-Audit Exit Criteria
1. **`[P0-1]`:** Evaluate Vanilla `G10_BBP` consistently (`supercritical_count >= 1`) across all single-step Arm B controls/attacks in `src/bbp_stealth_bench.py`, and re-frame Attack 3 vs Control 2 accurately around alignment-selective rejection.
2. **`[P1-1]`:** Support `sigma2_ref: float | None = None` in `CertifiedRankGrowthGate.__init__`, evaluate/report BOTH `known-sigma2_ref` (calibrated baseline) and `blind sigma2_ref=None` (`emp_med / mp_med`) regimes in `src/bbp_stealth_bench.py`, and disclose the known-baseline prerequisite for packed sub-BBP detection.
3. **`[P1-2]`:** Label `l2_gate_proj_calibrated` / `bulk_heavy_tail` clearly as synthetic moment-calibrated proxies in `STUDY_REPORT.md` / `sihlq_eval.py`, reconcile `4.30e6` vs `8.19e6` `kappa_sigma`, and fix `P2-1..P2-5` during cleanup.
