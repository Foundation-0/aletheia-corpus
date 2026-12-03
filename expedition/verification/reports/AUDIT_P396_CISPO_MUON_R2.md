# Blinded External Audit Report — `EXP-P396-CISPO-MUON-EXACT` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/` (`11` files, `4,778` lines, `246,999` B; plan commit `98203aeb217d4dabba277d8a2832b5add69a9d96` `<` R1 commit `1bae5f2893be68912872c7ae792811024253988a` `<` R2 remediation commit `ef16aabe4f0b1b4830d32f96e2c129428b9cf69c`; `PREREGISTRATION.md` `sha256:34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1`, `0` diff vs plan commit; `87` public + `42` private Pure-`Init` Lean `4.36.0` theorems in `Spec.lean`, `VerifyAxioms.lean`, `cispo_objective.py`, `verify_p396.py`, `test_p396.py`, `results.json`, `REPORT.md`; `Law 4: N0`, clean-room `0` reuse from `license: null` `MiniMax-M4`)
- **Audit Round:** `R2` (Independent Blinded External Adversarial Confirmation Audit + R1 Closure Verification, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T19:01Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` via `scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200` (`rc=0`, `elapsed=586.4s`, `duration_ms=585414`, `num_turns=7`, `37` strictly read-only tool calls [`23 read_file`, `14 grep_search`, `0` errors, `0` bash/write calls], `usage={input_tokens: 805138, output_tokens: 67459, cache_read_input_tokens: 619435, total_tokens: 872597}`, `prompt_lines=60`, `prompt_bytes=5860`, `prompt_sha256=db03168789663e8d7db0a5753d77e55e22f2227087d66f1273d088268242a4e6`, `raw_log_bytes=225824`, `raw_log_sha256=d0fb6b805eae46cb60c5c3dd6513e6054afc7483265d5ad043342ad4b9df380e`; extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P396_R2.md` [`65` lines, `11,049` B, `sha256=f2b14693b302b5f2eb70fe0f3f2e62f9ec4f0ee86f7486598ba1d29ea59615a6`]; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/p396_audit/r2/` `chmod -R a-w`, strictly blinded prompt `0` model/vendor/tier/CLI/R1 names, `POST_RO_SNAP_PARITY_RC=0`, cleaned + `rmdir` post-verdict so `SNAP_GONE=1`)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 11`** — all **`10/10` R1 findings (`2/2 P1 + 8/8 P2`) verified CLOSED**; blinded external R2 independently verified `0` P0s across all `87/87` Lean theorems, exact-`Q`, synthetic RL, Bernstein continuum, `192D` block-64, and `results.json`/`REPORT.md` metrics, and returned `REVISE` [`P0: 0 | P1: 1 | P2: 10`] solely on incomplete field coverage inside the degraded opt-in `--no-torch-scope --check-results` helper [`_check_saved_results_partial`]; Router confirmed the defense-in-depth gap and downgraded external `P1-1` -> **`P2-1`** because `--no-torch-scope` always emits `overall_pass=False` and `RC=1`, never certifies `PASS` or writes `results.json`, the authoritative `--check-results` mode enforces 100% canonical SHA-256 + `_strict_json_eq` parity, and saved `results.json` passes `3/3` `sv_min`/`sv_max` consistency + full-torch `ebbfd0b3...` verification)

---

## 1. Audited Target SHA-256 Manifest (`11` Files, `4,778` Lines, `246,999` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `Spec.lean` | 2,145 | 103,113 | `a51983b448f535feb50c204865e2b8ddfde0e853c2524863b315d668908e6414` |
| `VerifyAxioms.lean` | 89 | 3,566 | `2a0c43f53c01a16aa3d31a9f61e9751a35ee1bcec8c241c9b1dd6b5572be77ef` |
| `lakefile.toml` | 8 | 137 | `57fbcb8b2340dc63744905184217791e393d1c1dfcbc8dfa59a122b2326ff55c` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `PREREGISTRATION.md` | 90 | 12,085 | `34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1` |
| `REPORT.md` | 111 | 21,076 | `dc3bf1a75764d05a8e783bf7ce3d3dc9edcdf979d15fd2cb588c095a4a287f00` |
| `results.json` | 302 | 9,250 | `6396ce792c65c2ca43e6df7aa19575b0943b2a179f6f16884ecb4bfe3b360acb` |
| `cispo_objective.py` | 408 | 17,391 | `700f24264ef14114212542f3fc8578fd738d65b701668d1caa5de736a363d107` |
| `verify_p396.py` | 1,042 | 46,088 | `2d588546ba23bbfe60b5edff733cf2c2fcebe5aa266c882b49d9ea5f264d9be9` |
| `test_p396.py` | 578 | 34,175 | `80a86dffb8ba97b6f3ebc01513de937214aadab2a1916f08c7c9f92cdc272678` |
| **Snapshot Parity (`diff -rq`)** | 4,778 | 246,999 | `POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1` (`0` `.git`, `0` `.lake`, `0` `__pycache__`, `0` symlinks) |

---

## 2. R1 Closure Verification Matrix (`2/2 P1 + 8/8 P2 = 10/10 CLOSED`)

| R1 ID | R1 Defect Summary | Verified R2 Remediation Evidence | Status |
|---|---|---|---|
| **R1 P1-1** | PyTorch gates fail open on `ImportError` & omit `FP64`/`FP32` `< 0.02` thresholds | `verify_p396.py:491-503` (`validate_diag_spectral_band`) requires `available is True` and finite non-bool `< 0.02` across `fp64`, `fp32`, and `bf16`; `L721-726` requires non-`None` `0.0` BF16 `U_192` orthogonality error; `L896-900` requires `torch_check["available"] is True`; `L925-953` sets `verification_scope = "no_torch_fail_closed"` & `overall_pass = False` (`RC=1`) without Torch; bare `/usr/bin/python3 -I -B verify_p396.py` exits `RC=1` and `--check-results` raises `R5_20_TORCH_UNAVAILABLE`; `R5_19`/`R5_20` added (`20/20`). | **CLOSED** |
| **R1 P1-2** | Locked `PREREGISTRATION.md:48,62` unconditional `2×` Walsh coherence vs `9 <= c % 16` | `PREREGISTRATION.md` preserved 100% immutable (`34ebaf9c...`, `0` diff vs `98203aeb`) per Gate 8; `Spec.lean:1846-1848, 2059-2081` (`Had163_low_modes_match_walsh`, `M192_low_modes_coherence_eq_64`) + `L1840-1842, 2043-2055` formalize both sides of the sharp boundary; `verify_p396.py:688-709, 736-740, 760-765` verifies `16/64` (`c%16<9`) and `8/32` (`9<=c%16`); `results.json:115-116` & `REPORT.md:16-17, 76-81` record `h_c2_4_status = "STRUCTURAL_TIGHTENING_9_LE_C_MOD_16"`. | **CLOSED** |
| **R1 P2-1** | Spurious `"4 * (1 + b) * p_old_rare = 0.00096"` barrier in `REPORT.md:36` & comment | `REPORT.md:36` and `verify_p396.py:253-256` corrected to exact per-token dead-zone boundary `p_new > (1 + b) * p_old = 1.2 * 0.0002 = 0.00024` vs initial softmax `~0.02`/token (`~0.08` total). | **CLOSED** |
| **R1 P2-2** | `Null-2` computed inline instead of driving a rollout helper | `cispo_objective.py:185-219` adds `evaluate_unguarded_turn_penalty_rollout`, called in `verify_p396.py:345-349` and tested in `test_p396.py:186-213`. | **CLOSED** |
| **R1 P2-3** | `_parse_float_finite` accepted `1e-999` underflow, `-0.0`, unbounded literals | `verify_p396.py:80-101` enforces `MAX_JSON_NUM_CHARS = 64`, `math.copysign(1.0, val) != 1.0`, and non-zero mantissa digit underflow check; tested at `test_p396.py:280-308`. | **CLOSED** |
| **R1 P2-4** | `cmax_turn_budget_contraction` at `C_max = 0` & missing `Δ / (1 - C_max)` theorem | `Spec.lean:605-685` tightens `cmax_turn_budget_contraction` to `0 < C_max < 1` (`REPORT.md:32` discloses `C_max = 0` boundary) and formalizes both `cmax_cumulative_drift_bound` and `cmax_cumulative_drift_strict` (listed in `VerifyAxioms.lean:29-30`, bringing public theorems to `87/87`). | **CLOSED** |
| **R1 P2-5** | `R5_14`/`R5_15` tested `m64` (`64×64`) instead of full `192×192` `M_192` | `verify_p396.py:792-794, 839-846` constructs `m192_flipped` (`192×192`) and verifies `R5_14_M192_SIGN_FLIP_PERTURB` (`max_abs=2`) and `R5_15_M192_WRONG_SELF_INVERSE` (`max_abs=80`) directly on `m192`; tested at `test_p396.py:429-436`. | **CLOSED** |
| **R1 P2-6** | `overall_pass` omitted `cispo_sign_preserved` / `grpo_dead_zone_cases == 8`; `(0.20, 1.0)` gap | `verify_p396.py:943-944` conjoins `cispo_sign_preserved` and `grpo_dead_zone_cases == 8`; `cispo_objective.py:257-263` raises `R5_06_CMAX_BREAKS_RLEX` on rewards in `(0.20, 1.0)` when `strict_r_lex_margin=True`. | **CLOSED** |
| **R1 P2-7** | `aletheia mutate` on `cispo_objective.py` only `21/31` (`67.74%`) | Live `aletheia mutate --max-mutants 0` on `cispo_objective.py` now kills **`37/37 = 100.0%`** (`0` survivors, `null_mutant=passed`), and on `verify_p396.py` kills **`49/49 = 100.0%`** (`0` survivors). | **CLOSED** |
| **R1 P2-8** | Standalone `.git` `audit-check --prereg-check` flags & Torch expectation undocumented | `REPORT.md:91-111` documents exact venv `3x -I -B`, bare Python fail-closed behavior (`RC=1`), and commit-pinned `--plan-commit` / `--data-commit HEAD` `audit-check` command (`RC=0`, `0` findings). | **CLOSED** |

---

## 3. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Lean `4.36.0` Kernel & Axiom Verification (`Spec.lean`, `VerifyAxioms.lean`):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `nice -n 10 lake build`: **PASS (`RC=0`, `7` jobs, `0` errors, `0` warnings; `lake-manifest.json` `packages: []`)**.
  - `nice -n 10 lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `87` axiom lines, `0` errors)** — exact ordered 1-to-1 match (`exact_ordered_match=True`, `missing=set()`, `extra=set()`) with all **`87`** public theorems (`+ 42` private theorems) in `Spec.lean`: **`4` `[]`, `14` `[propext]`, `69` `[propext, Quot.sound]`, `0` forbidden axioms (`Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`)**.
  - `nice -n 10 lake env leanchecker --fresh Spec`: **PASS (`LEANCHECKER_SPEC_RC=0`)**.
  - `nice -n 10 lake env leanchecker --fresh VerifyAxioms`: **PASS (`LEANCHECKER_VERIFY_RC=0`)** (`.lake` deleted immediately afterwards; `git status -s` empty).
  - Source keyword scan (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice|\bFloat\b|noncomputable `): `0` code hits (`Spec.lean:22` header comment only).
- **Zero-Env `3x -I -B` Python Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - `verify_p396.py --check-results` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** canonical JSON `stdout` (`sha256: ebbfd0b3f4e8aaad452496591c74d102354aff391ea538561cc3938a26127d32`, identical to `results.json` canonical SHA-256 `ebbfd0b3f4e8aaad452496591c74d102354aff391ea538561cc3938a26127d32`), `verification_scope=full_torch_verified`, `overall_pass=True`, `wall_s=1.4268..3.0177`, `max_rss_kb=575456..591988`.
  - `test_p396.py -v` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), `12/12` tests OK** across all 3 runs (`4.853s..6.635s`).
  - Bare `/usr/bin/python3 -I -B` fail-closed verification: `verify_p396.py` exits **`RC=1`** (`verification_scope=no_torch_fail_closed`, `overall_pass=False`); `verify_p396.py --check-results` exits **`RC=1`** (`ValueError: R5_20_TORCH_UNAVAILABLE`); `verify_p396.py --no-torch-scope --check-results` exits **`RC=1`** (`verification_scope=no_torch_partial`, `overall_pass=False`); `test_p396.py -v` exits **`RC=0`** (`12/12` OK in `2.385s`).
- **`aletheia mutate --max-mutants 0` (`--work-root $STUDY --test-cmd "$PY_GPU -I -B test_p396.py" --workers 4`):**
  - `verify_p396.py`: **PASS (`49/49 = 100.0%` killed, `0` survivors, `null_mutant=passed`, `truncated=False`)**.
  - `cispo_objective.py`: **PASS (`37/37 = 100.0%` killed, `0` survivors, `null_mutant=passed`, `truncated=False`)**.
- **Aletheia Static, R4, Lean & Hygiene Audit (`audit-check --safety-scan --include-host-hygiene --prereg-check --plan-commit 98203aeb217d --data-commit ef16aabe4f0b --lean-audit --allow-project-import Spec --scripts verify_p396.py --strict-ancestors --json`):**
  - **PASS (`RC=0`, `0` findings):** `files_scanned=11`, `py_files_scanned=3`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_sha256=ebbfd0b3...`), `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`, `symlink_count=0`.
- **Independent Numeric Consistency (`results.json` `matrix_diag_64x64`):**
  - `fp64`: `sv_min=0.9999`, `sv_max=0.999905`, `max_dev_from_1=0.0001` (`match=True`).
  - `fp32`: `sv_min=0.9999`, `sv_max=0.999905`, `max_dev_from_1=0.0001` (`match=True`).
  - `bf16`: `sv_min=0.992188`, `sv_max=1.0`, `max_dev_from_1=0.007812` (`match=True`).

---

## 4. Enumerated R2 Findings & Calibration (`P0: 0 | P1: 0 | P2: 11`)

### `[P0]` Critical — None

Zero Lean kernel/soundness/axiom defects across all `87/87` public + `42` private theorems, zero Bernstein chain or `192D` orthogonality/coherence gaps, zero metric/JSON fabrication, and zero clean-room quarantine issues.

### `[P1]` Significant — None

Blinded external R2 (`BLIND_AUDIT_P396_R2.md:17`) flagged `_check_saved_results_partial` (`P1-1`), which the Router verified directly in `verify_p396.py:969-996` and calibrated to **`P2-1`** below because `--no-torch-scope` is an explicit degraded diagnostic mode that always fails closed (`overall_pass = False`, `RC = 1`), never writes `results.json`, and is bypassed by the authoritative `--check-results` path (canonical SHA-256 + `_strict_json_eq`).

### `[P2]` Minor / Defense-in-Depth Hardening (`11` Non-Blocking Items)

| ID | Origin | File:Lines | Verified Technical Observation | Recommended Hardening |
|---|---|---|---|---|
| **P2-1** | *(Ext. P1-1, downgraded)* | `verify_p396.py:969-996`; `REPORT.md:97` | `_check_saved_results_partial` (reached only under degraded `--no-torch-scope --check-results`, which always emits `overall_pass=False` & `RC=1`) checks `overall_pass is True`, `verification_scope`, `validate_diag_spectral_band`, `u192_bf16 == 0.0`, and `available`/`all_token_grads_nonzero`, but skips disk `matrix_diag_tol_ok`/`kg3_pass`/`kg4_pass`/`part_d_pass`, `sv_min`/`sv_max` vs `max_dev_from_1` consistency, `grpo_dead_zone_rescued_frac == 0.75`, and `type(...) is float` on `u192_bf16_orthog_*_max_err` (`False == 0.0`). | Recompute `max_dev_from_1` from `sv_min`/`sv_max`, check disk `matrix_diag_tol_ok`/`kg3_pass`/`kg4_pass`/`part_d_pass` `is True`, `grpo_dead_zone_rescued_frac == 0.75`, and `type(err) is float and err == 0.0`. |
| **P2-2** | *(Ext. P2-1)* | `VerifyAxioms.lean:1-89` | `#print axioms` prints axiom sets without an in-file programmatic whitelist check, and build/leanchecker/audit logs are not persisted inside the study directory (intentional `.lake`/`ELF=0` workspace hygiene; verified live by external audit). | Optionally keep a read-only external verification receipt or `CoreM` whitelist check in future studies if desired. |
| **P2-3** | *(Ext. P2-2)* | `PREREGISTRATION.md:48,62`; `Spec.lean:1840-2085` | Locked `PREREGISTRATION.md:48` states an unconditional `2×` Walsh coherence bound (`<= 8` / `<= 32`), whereas `c % 16 < 9` attains `16`/`64`; both sides of the sharp boundary are formally proved in `Spec.lean` and explicitly disclosed via `STRUCTURAL_TIGHTENING_9_LE_C_MOD_16` (`results.json:115-116`, `REPORT.md:76-81`). | Keep locked `PREREGISTRATION.md` immutable under Gate 8; disclosure already complete. |
| **P2-4** | *(Ext. P2-3)* | `PREREGISTRATION.md:20`; `Spec.lean:605` | Locked `PREREGISTRATION.md:20` states `(1 - C_max) * sum < 1` for `0 <= C_max < 1`, whereas at `C_max = 0, T > 0` the product equals `1`; `Spec.lean:605` requires `0 < C_max < 1` and `REPORT.md:32` discloses the `C_max = 0` boundary. | Already accurately disclosed in `Spec.lean` and `REPORT.md`. |
| **P2-5** | *(Ext. P2-4)* | `PREREGISTRATION.md:36`; `Spec.lean:1308` | Locked `PREREGISTRATION.md:36` cites `piecewise_bernstein5_bounds` whereas the Lean symbol is `piecewise_bernstein5_nonneg`. | Cosmetic symbol-name note only (keep locked preregistration immutable). |
| **P2-6** | *(Ext. P2-5)* | `cispo_objective.py:326,385` | `cispo_surrogate_step` clamps `log_r` to `[-40.0, 40.0]` (`L326`), whereas `cispo_torch_loss` clamps `log_ratio` to `[-20.0, 20.0]` (`L385`); equivalent for all normal/tested ratios, diverges only for `|log_r| > 20` with `1 - a < exp(-20)`. | Align both functions to the same log-ratio clamp constant. |
| **P2-7** | *(Ext. P2-6)* | `verify_p396.py:1017` | `--write-results` uses `RESULTS_PATH.write_text(...)` directly rather than `O_NOFOLLOW`/`O_EXCL` atomic write + `os.replace` and guarded `OSError`. | Switch `--write-results` to a sibling temp write (`O_CREAT | O_EXCL | O_NOFOLLOW`) + `os.replace`. |
| **P2-8** | *(Ext. P2-7)* | `verify_p396.py:132-136` | `_try_import_torch` checks `find_spec("torch")` then runs bare `import torch` without `try/except ImportError` fallback if a partial/broken install raises on import. | Wrap `import torch` in `try/except ImportError: return None` so broken installs fail closed via `R5_20_TORCH_UNAVAILABLE`. |
| **P2-9** | *(Ext. P2-8)* | `test_p396.py:249-265, 499-574` | Torch-dependent sub-assertions inside `test_primitive_validators_and_boundaries` and `test_fail_closed_without_torch_and_cli_modes` run conditionally on `torch_mod is not None` / `has_torch`, silently skipping those branches under bare `/usr/bin/python3` (`12/12` methods pass under both). | Use dedicated `@unittest.skipUnless` methods or note the torch-branch guard in bare-env reporting. |
| **P2-10** | *(Ext. P2-9)* | `verify_p396.py:129, 989` | `_strict_json_eq` compares floats via `left == right` (`-0.0 == 0.0`, mitigated by `strict_json_loads` rejecting `-0.0` and primary `--check-results` canonical string check); `L989` uses `!= 0.0` instead of type-strict `float` comparison. | Compare float sign with `math.copysign` in `_strict_json_eq` and require `type(err) is float and err == 0.0` at `L989`. |
| **P2-11** | *(Ext. P2-10)* | `cispo_objective.py:62` | `_require_finite_float` calls `float(val)` without catching `OverflowError` on huge integers (e.g. `10**400`), raising `OverflowError` instead of named `ValueError(f"{code}: ...")`. | Catch `OverflowError` on `float(val)` and re-raise as `ValueError(f"{code}: ...")`. |

---

## 5. Final R2 Sign-Off Summary

- **Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 11`) — **`EXP-P396-CISPO-MUON-EXACT` (`@ef16aabe4f0b`) clears R2 confirmation.**
- **Key Receipts:** `10/10` R1 findings closed (`2/2 P1 + 8/8 P2`); `87/87` public + `42` private Pure-`Init` Lean `4.36.0` theorems (`4` `[]`, `14` `[propext]`, `69` `[propext, Quot.sound]`, `0` bad axioms, `leanchecker --fresh Spec,VerifyAxioms RC=0`); `3x -I -B` bit-identical (`ebbfd0b3f4e8aaad452496591c74d102354aff391ea538561cc3938a26127d32`, `12/12` `test_p396.py`); bare Python fails closed (`RC=1`); `aletheia mutate --max-mutants 0` **`49/49 = 100.0%`** (`verify_p396.py`) & **`37/37 = 100.0%`** (`cispo_objective.py`); `aletheia audit-check` **`0` findings** (`r4=1/1`, `--prereg-check`, `--lean-audit`, `--safety-scan --include-host-hygiene`, `--strict-ancestors`); `POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1`.
