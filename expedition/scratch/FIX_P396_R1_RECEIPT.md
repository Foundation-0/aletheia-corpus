# Remediation Closure Receipt — `EXP-P396-CISPO-MUON-EXACT` (`R1 -> R2`)

- **Worker:** `fix-p396-r1` (`engineer`)
- **Audit Target:** `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/`
- **Source Audit Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_P396_CISPO_MUON_R1.md` (`P0: 0 | P1: 2 | P2: 8`)
- **Git Commits (Standalone Study Repo):**
  - **Plan Commit (Immutable Prereg):** `98203aeb217d4dabba277d8a2832b5add69a9d96` (`PREREGISTRATION.md` untouched, `0` diff, `sha256:34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1`)
  - **R1 Implementation Commit:** `1bae5f2893be68912872c7ae792811024253988a`
  - **R2 Remediation Commit (`HEAD`):** `ef16aabe4f0b1b4830d32f96e2c129428b9cf69c`
- **Execution Scope:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, single-thread BLAS, `0` local GPU launches, `nice -n 10`). No GPU rerun required (pure-`Init` Lean + exact-`Q` + CPU PyTorch study).

---

## 1. Finding-by-Finding Closure Matrix (`2/2 P1 + 8/8 P2 = 10/10 Closed`)

| ID | Severity | Files Modified | Closure Summary |
|---|:---:|---|---|
| **P1-1** | `P1` | `verify_p396.py`, `test_p396.py`, `results.json`, `REPORT.md` | Eliminated all `torch`-absent fail-open paths (`kg3_pass`, `kg4_pass`, `part_d_pass`, `overall_pass` now strictly require live PyTorch, emitting `verification_scope = "no_torch_fail_closed"` and `RC=1` when absent). Added explicit `--no-torch-scope` diagnostic flag recording `verification_scope = "no_torch_partial"` (never emits `overall_pass = True` or `kg3/kg4/part_d = True`, exits `RC=1`; `--no-torch-scope --check-results` validates non-torch exact recomputation + saved JSON torch receipts). Added `validate_diag_spectral_band()` explicitly gating `FP64`, `FP32`, and `BF16` `< 0.02`, plus R5 controls `R5_19_SPECTRAL_TOL_EXCEEDED` and `R5_20_TORCH_UNAVAILABLE` (`20/20` R5 total). |
| **P1-2** | `P1` | `Spec.lean`, `VerifyAxioms.lean`, `verify_p396.py`, `test_p396.py`, `results.json`, `REPORT.md` | Preserved `PREREGISTRATION.md` **100% verbatim/immutable** (`sha256:34ebaf9c...`, `0` diff). Formalized the exact sharp boundary on both sides in Pure-`Init` Lean (`Had163_low_modes_match_walsh` `dot = 16` on `c < 9`, `M192_low_modes_coherence_eq_64` `dot = 64` on `c % 16 < 9` vs `≤ 8` / `≤ 32` on `9 ≤ c % 16`), verified both `< 9` (`16`/`64`) and `≥ 9` (`8`/`32`) maxima in `verify_p396.py` / `results.json`, and documented `H-C2.4` honestly as **`STRUCTURAL_TIGHTENING_9_LE_C_MOD_16`** in `results.json`, `verify_p396.py`, and `REPORT.md`. |
| **P2-1** | `P2` | `REPORT.md`, `verify_p396.py` | Removed spurious `"4 * (1 + b) * p_old_rare = 0.00096"` claim from `REPORT.md` and `verify_p396.py`; accurately stated per-token GRPO dead-zone boundary `p_new > (1 + b) * p_old = 0.00024` separately from initial softmax mass `~0.02`/token (`~0.08` total). |
| **P2-2** | `P2` | `cispo_objective.py`, `verify_p396.py`, `test_p396.py`, `results.json` | Added explicit unguarded exact-`Q` rollout comparator `evaluate_unguarded_turn_penalty_rollout()` in `cispo_objective.py` and drove `Null-2` (`C_max = 6/5` on `[1, 1, 1/5, 0] -> [1, -1/5, 1/5, 0]`, `ordering_violated = True`) through it, cleanly separating the rollout ablation from the guarded `R5_05_CMAX_GE_ONE` API refusal. |
| **P2-3** | `P2` | `verify_p396.py`, `test_p396.py` | Hardened `strict_json_loads()` with `_parse_int_bounded` (`<= 64` chars), `_parse_float_finite` (rejecting `> 64` chars, `1e999` overflow, `1e-999` non-zero underflow, and signed `-0.0`/`-0e0` via `math.copysign`), `_reject_json_constant` (zero `.throw()`), and recursive `_strict_json_eq()` (`True != 1`, `0 != 0.0`), with full boundary unit tests. |
| **P2-4** | `P2` | `Spec.lean`, `VerifyAxioms.lean`, `REPORT.md` | Tightened `cmax_turn_budget_contraction` to `0 < C_max < 1` and `T > 0` proving `0 < (1 - C_max) * geomSum < 1`, added constructive `qDiv` (`0` extra axioms), formalized `cmax_cumulative_drift_bound` (`0 ≤ C_max < 1, Δ ≥ 0 -> Δ * geomSum ≤ Δ / (1 - C_max)`) and `cmax_cumulative_drift_strict` (`0 < C_max < 1, Δ > 0 -> strict <`), and documented the `C_max = 0` boundary in `REPORT.md`. |
| **P2-5** | `P2` | `verify_p396.py`, `test_p396.py`, `results.json` | Parameterized `error_code` on `verify_scaled_orthog_int()`, ran direct full `192×192` `M_192` right/left integer orthogonality (`m192_orthog_{right,left}_err = 0`), and wired `R5_14_M192_SIGN_FLIP_PERTURB` (`max_abs = 2`) and `R5_15_M192_WRONG_SELF_INVERSE` (`max_abs = 80`) directly on `192×192` `m192_flipped` / `m192`. |
| **P2-6** | `P2` | `verify_p396.py`, `cispo_objective.py`, `test_p396.py` | Conjoined `part_a_q["cispo_sign_preserved"]` and `part_a_q["grpo_dead_zone_cases"] == 8` (plus `torch_verified` & `verification_scope == "full_torch_verified"`) into `overall_pass`; rejected mid-range rewards in `(R_LEX_PARTIAL_MAX, R_LEX_VERIFIED)` (`(0.20, 1.0)`) with `R5_06_CMAX_BREAKS_RLEX` in `apply_turn_quantile_penalties()` when `strict_r_lex_margin=True`. |
| **P2-7** | `P2` | `test_p396.py` | Added full unit & boundary tests covering `_require_int`, `_require_finite_float`, `_require_fraction`, `b = 0` acceptance, empty `costs`, mismatched sequence lengths, `R_lex` gap rejection, `evaluate_unguarded_turn_penalty_rollout`, and `cispo_torch_loss` guards — lifting `aletheia mutate --max-mutants 0` on `cispo_objective.py` from `21/31` (`67.74%`) to **`37/37` (`100.0%`)** while keeping `verify_p396.py` at **`49/49` (`100.0%`)**. |
| **P2-8** | `P2` | `REPORT.md` | Documented exact standalone-repo `aletheia audit-check` commit pins (`--plan-commit 98203aeb217d4dabba277d8a2832b5add69a9d96 --data-commit HEAD`) and explicit PyTorch venv (`$HOME/.venvs/aletheia-gpu/bin/python3`) vs bare `/usr/bin/python3` fail-closed scope rules. |

---

## 2. Independent Verification Receipts

- **Live Lean `4.36.0` (Isolated `/tmp` Build — `.lake` Never Left in Study Dir):**
  - `lake build`: **PASS (`RC=0`, `7` jobs, `0` warnings, `0` errors; `packages: []`)**.
  - `lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `87/87` public theorems)** — `4 []`, `14 [propext]`, `69 [propext, Quot.sound]`, **`0` `Classical.choice` / `sorryAx` / `ofReduceBool` / `trustCompiler` / `native_decide`**.
  - `lake env leanchecker --fresh Spec`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
- **`3x -I -B` Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, single-thread BLAS):**
  - `verify_p396.py --check-results` across `-I -B`, `-I -O -B`, `-I -B -W error`: **PASS (`RC=0/0/0`), BIT-IDENTICAL canonical stdout** (`sha256: ebbfd0b3f4e8aaad452496591c74d102354aff391ea538561cc3938a26127d32`, `verification_scope=full_torch_verified`, `overall_pass=True`, `wall_s=1.30..2.92`, `max_rss_kb=583452..587500`).
  - `test_p396.py` across `-I -B`, `-I -O -B`, `-I -B -W error`: **PASS (`RC=0/0/0`, `12/12` OK)**.
- **Bare `/usr/bin/python3 -I -B` Fail-Closed Checks:**
  - `verify_p396.py`: **FAIL-CLOSED (`RC=1`, `verification_scope=no_torch_fail_closed`, `overall_pass=False`)**.
  - `verify_p396.py --check-results`: **FAIL-CLOSED (`RC=1`, `ValueError: R5_20_TORCH_UNAVAILABLE`)**.
  - `verify_p396.py --no-torch-scope --check-results`: **PARTIAL CHECK + FAIL-CLOSED EXIT (`RC=1`, `verification_scope=no_torch_partial`, `overall_pass=False`)**.
  - `test_p396.py`: **PASS (`RC=0`, `12/12` OK)**.
- **`aletheia mutate --max-mutants 0` (`--workers 4 --timeout 60`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_p396.py`):**
  - `verify_p396.py`: **PASS — `49/49 = 100.0%` killed (`0` survivors, `truncated=False`, `null_mutant=passed`)**.
  - `cispo_objective.py`: **PASS — `37/37 = 100.0%` killed (`0` survivors, `truncated=False`, `null_mutant=passed`)**.
- **`aletheia audit-check`:**
  - Brief Gate 4 (`python3 -B -m aletheia audit-check ... --plan-commit 98203aeb217d --data-commit ef16aabe4f0b1b4830d32f96e2c129428b9cf69c --lean-audit --allow-project-import Spec --strict-ancestors`): **PASS (`RC=0`, `0` findings)**, `files_scanned=11`, `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`, `symlink_count=0`.
  - Full R4 (`$HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ... --plan-commit 98203aeb217d4dabba277d8a2832b5add69a9d96 --data-commit HEAD --lean-audit --allow-project-import Spec --scripts verify_p396.py --strict-ancestors`): **PASS (`RC=0`, `0` findings, `r4=1/1`)**, `ELF=0`, `PYCACHE=0`.

---

## 3. Remediated 11-File SHA-256 Manifest (`HEAD = ef16aabe4f0b1b4830d32f96e2c129428b9cf69c`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `Spec.lean` | 2,145 | 103,113 | `a51983b448f535feb50c204865e2b8ddfde0e853c2524863b315d668908e6414` |
| `VerifyAxioms.lean` | 89 | 3,566 | `2a0c43f53c01a16aa3d31a9f61e9751a35ee1bcec8c241c9b1dd6b5572be77ef` |
| `lakefile.toml` | 8 | 137 | `57fbcb8b2340dc63744905184217791e393d1c1dfcbc8dfa59a122b2326ff55c` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `PREREGISTRATION.md` | 90 | 12,085 | `34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1` *(unchanged)* |
| `REPORT.md` | 111 | 21,076 | `dc3bf1a75764d05a8e783bf7ce3d3dc9edcdf979d15fd2cb588c095a4a287f00` |
| `results.json` | 302 | 9,250 | `6396ce792c65c2ca43e6df7aa19575b0943b2a179f6f16884ecb4bfe3b360acb` |
| `cispo_objective.py` | 408 | 17,391 | `700f24264ef14114212542f3fc8578fd738d65b701668d1caa5de736a363d107` |
| `verify_p396.py` | 1,042 | 46,088 | `2d588546ba23bbfe60b5edff733cf2c2fcebe5aa266c882b49d9ea5f264d9be9` |
| `test_p396.py` | 578 | 34,175 | `80a86dffb8ba97b6f3ebc01513de937214aadab2a1916f08c7c9f92cdc272678` |
