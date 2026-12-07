# Blinded External Audit Report — `EXP-P400-BECKMANN-BBP-EXACT` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` (`14` files, `5,808` lines, `245,725` B; commit `9e961d4` on `main`, plan commit `e03438a24ef8` `<` data commit `9e961d4`, `PREREGISTRATION.md` untouched `sha256:3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6`, `82/82` Pure-`Init` Lean `4.36.0` theorems in `Spec.lean`, `VerifyAxioms.lean`, exact-$\mathbb{Q}$ verifier `verify_p400.py`, zero-dep `G10_BBP` gate `bbp_early_stop.py`, `test_p400.py`, `results.json`, `REPORT.md`; `Law 4: N1`, strict clean-room `0` reuse from `license:null` `FlorentinCDX/BTM-website`)
- **Audit Round:** `R2` (Independent Blinded Cross-Family External Verification + R1 Closure Audit, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T18:35Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (cross-family switch from R1 `commandcode`/`deepseek-v4-pro`, invoked via `PYTHONDONTWRITEBYTECODE=1 nice -n 10 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/p400_audit/r2 --prompt $HOME/.cache/aletheia-snaps/p400_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/p400_audit/qwen_r2.log`, `rc=0`, `elapsed=562.2s`, `duration_ms=560940`, `num_turns=12`, `35` assistant messages, `34` strictly read-only tool calls [`24 read_file + 9 grep_search + 1 glob`, `0` shell/write/edit/subagent calls], `subtype=success`, `is_error=False`, `usage={input_tokens: 999434, output_tokens: 59579, cache_read_input_tokens: 847167, total_tokens: 1059013}`; `prompt_bytes=7949` `prompt_sha256=3f64004fb0bcc5a29833ab2e727e3a16600b05930f86a12a42f009a950f5b98c`, `raw_log_bytes=259234` `raw_log_sha256=b5bc18d317e421527f14bba1b32149321e50448004664638e8bcb601e1c47eda`; extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P400_R2.md` [`152` lines, `15,759` B, `sha256=ed063a475f44f8a134362846fa72f44a21943476905da28fed1678d9486e3716`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt `0` model/vendor/tier/CLI/R1 names, `POST_AUDIT_SNAP_PARITY_RC=0`, cleaned + `rmdir` after verdict)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 4`**; **R1 `3/3 P1 + 12/12 P2` CLOSED**)
  - *External-vs-Router Adjudication:* Blinded external `qwen4-max` confirmed `0` `P0` defects across all `82/82` theorems, exact-$\mathbb{Q}$ Part A/B checks, `bbp_early_stop.py`, `results.json`, and `REPORT.md`, and returned `REVISE` (`P0: 0 | P1: 1 | P2: 3`) solely because read-only execution prevented observing `aletheia mutate`'s guard-level kill scope (causing it to classify `test_p400.py`'s lack of direct calls to `run_part_b_lora_benchmark()` as unsubstantiated `KG-R5` mutation killing). Router live execution independently reproduced **`90/90` (`100.0%`)** killed on `verify_p400.py` and **`59/59` (`100.0%`)** killed on `bbp_early_stop.py` (`0` survived, `truncated=False`, `null_mutant=passed`) alongside `3x -I -B --live-lean --check-report REPORT.md` matching disk `results.json` bit-identically (`9b9721bc...`), disproving the `P1` claim-falsification half while retaining the underlying standalone `test_p400.py` LoRA-benchmark integration coverage gap as **`P2-1`**, plus **`P2-2..4`** (`qwen4-max`'s `3` minor hardening/docstring items).

---

## 1. Audited Target SHA-256 Manifest (`14` Files, `5,808` Lines, `245,725` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `.gitignore` | 5 | 47 | `2448bd6a1ce866f6613e63d5e86d089fba828c0611d720657e7ce64f05ef5ae7` |
| `PREREGISTRATION.md` | 93 | 12,650 | `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6` |
| `REPORT.md` | 117 | 15,975 | `7479a4dfa6b2466b921dba4b5cece7f34b614ceb1c67c65eaf387105cac53f34` |
| `Spec.lean` | 1,412 | 59,783 | `b919407743e183d4822d7a8f74e15238745b3d3c0e67abc5051ff23bb070ef7f` |
| `VerifyAxioms.lean` | 84 | 3,600 | `dc93b7dc24b982fc590c4aed79d84c8150f64ea99c38590927e4e6133e5c0291` |
| `bbp_early_stop.py` | 687 | 24,648 | `4e73e5047ed0e0505362e41ebba45bf06374b57a9c1572dd49a7c5c9ec458dff` |
| `cartography/frontier_portals.md` | 10 | 1,283 | `3ef119a512092f5746a4390e2395b9dc0202bcaf7151fa4da157dd45a930bac3` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lakefile.toml` | 8 | 139 | `2d934badc25d42d4f9b4555a7c067928bb46cdd5a1a800989f0c77cd071f3772` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `results.json` | 467 | 13,143 | `9b9721bc640731a25100f03ed0a7c3ee5cfd0239738dcd1b0bf304540c59fbcf` |
| `test_p400.py` | 1,151 | 49,646 | `23b229c312348ba0400abbccf37b503de8d622f829391a021866bff87298cafc` |
| `verification/AUDIT_LOG.md` | 6 | 1,688 | `c5a448c4c4b6b59a5d3d4cf865eb9cac9b0b575d7d361b7f773227e308041478` |
| `verify_p400.py` | 1,763 | 63,005 | `3577db12b5e290b0a3a8658cc3a16d92c7cb212c23c550f8da7b5d4f5bb1e3f7` |
| **Snapshot Parity (`diff -rq`)** | 5,808 | 245,725 | `POST_AUDIT_SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `0` symlinks) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Preregistration Lock Integrity (`PREREGISTRATION.md`):**
  - `sha256sum`: `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6` (unchanged vs R1 lock; `git -C studies/p400_beckmann_bbp_exact diff e03438a24ef8..9e961d4 -- PREREGISTRATION.md` = `0` lines).
- **Lean `4.36.0` Kernel, Checker & Full-Environment Audit (Isolated Temp Dir):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `lake build` (`7` jobs): **PASS (`RC=0`)**; `lakefile.toml` has `0` external packages and `lake-manifest.json` has `"packages": []`.
  - `lake env leanchecker --fresh Spec`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - `lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `82` lines)**: exact 1-to-1 ordered match with all `82` theorems in `Spec.lean` (`31` core + `30` Part A + `21` Part B, `EXACT_ORDER_MATCH=True`, `MISSING=set()`, `EXTRA=set()`): `11` zero-axiom (`[]`), `5` `[propext]`, `66` `[propext, Quot.sound]`, **`0` forbidden axioms**.
  - Independent `FullEnvAudit.lean` (`Lean.collectAxioms` across all `Spec.*` and `_private.Spec.*` constants): **`FULL_ENV_TOTAL=353 PRIV_COUNT=0 BAD_AXIOMS=0`** (`FULL_ENV_RC=0`).
  - Source keyword hygiene grep (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice|\bFloat\b|noncomputable `): `0` code occurrences (`Spec.lean:6` comment-only); `0` bare `assert`s across all `3` Python modules.
- **`3x -I -B` Python Parity, `--check-report` & Live `results.json` Parity (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`):**
  - `verify_p400.py --check-report REPORT.md` (`-I -B`, `-I -O -B`, `-I -B -W error`) + default `verify_p400.py` (`-I -B`): **PASS (`RC=0`), BIT-IDENTICAL** `stdout` (`sha256: 0ce66e5bae5a42d8c70a27abac89d61ec3e5c62d993f3cff2ea87dd4ccfa3e24`, `wall_s=24.617..44.225`, `max_rss_kb=63980..64484`, `live_lean=False`).
  - `verify_p400.py --live-lean --check-report REPORT.md` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0`), BIT-IDENTICAL** across all `3` modes (`sha256: 9b9721bc640731a25100f03ed0a7c3ee5cfd0239738dcd1b0bf304540c59fbcf`, `wall_s=115.546..146.790`, `max_rss_kb=63804..64228`, `live_lean=True`), and **BIT-IDENTICAL to disk `results.json`** (`LIVE_3X_AND_DISK_IDENTICAL=1`, `overall_pass=True`, `KG_A_EXACT_Q=True`, `KG_B_EXACT_Q=True`, `KG_B_BENCHMARK=True`, `KG_R5_CONTROLS=True`, `KG_LEAN_LIVE=True`, `24/24` R5 controls).
  - `test_p400.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0`), BIT-IDENTICAL** `stdout` (`sha256: 4b1b884b080b6bb35dd4089120faa2da8cbae737a10cb5231a122ac5808d7b18`, `ALL_TESTS_PASSED`).
- **Mutation Testing (`aletheia mutate --max-mutants 0 --work-root ... --test-cmd "python3 -I -B test_p400.py" --workers 2 --json`):**
  - `verify_p400.py`: **`90/90` killed (`100.0%`)**, `0` survived, `truncated=False`, `null_mutant=passed`.
  - `bbp_early_stop.py`: **`59/59` killed (`100.0%`)**, `0` survived, `truncated=False`, `null_mutant=passed`.
- **Aletheia Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check .../p400_beckmann_bbp_exact --safety-scan --include-host-hygiene --prereg-check --plan-commit e03438a24ef8 --data-commit 9e961d4 --lean-audit --allow-project-import Spec --strict-ancestors --json`, both default and `--scripts .../verify_p400.py`):**
  - **PASS (`rc=0`, `0` findings)**: `files_scanned=14`, `py_files_scanned=3`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `stdout_bit_identical=True`, `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `prereg_check=True` (`plan=e03438a24ef888f8caddae66a5587794f363ff4a < data=9e961d4c0bfdb16d75f2631e565ab92707beb3e0`), `audit_log.valid=True`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. R1 Closure Verification (`3/3 P1 + 12/12 P2` — 100% CLOSED)

| R1 ID | Verification Evidence on `9e961d4` | Status |
|---|---|---|
| **R1 `P1-1`** | `verify_p400.py:314-418, 534-630, 1638-1645` enforces `verify_hodge_identities` (`HODGE_NONORTHOGONAL`) & `verify_dirichlet_pythagoras` (`HODGE_PYTHAGORAS_MISMATCH`), gates `KG_A_EXACT_Q` & `overall_pass` on all 6 Part A booleans (`is True`), covered by `R5-19..20` and `test_p400.py`. | **CLOSED** |
| **R1 `P1-2`** | `Spec.lean:863-959` defines `IsBoundedSignAligned` (`c = 0 ∨ (intSign c = intSign f ∧ intAbs c ≤ intAbs f)`), proves sharp `intAbs_sub_lt_of_sign_aligned_lt_twice` (`\|c\| < 2\|f\|`), `intAbs_sub_lt_of_bounded_sign_aligned_ne_zero`, `intAbs_sub_le_of_bounded_sign_aligned`, and genuinely derives `beckmann_cycle_subtraction_strict_improvement` without assuming pointwise drop. | **CLOSED** |
| **R1 `P1-3`** | `verify_p400.py:684-693, 719-744, 1646-1669` enforces `BBP_GAP_IDENTITY_MISMATCH` and `BBP_OVERLAP_OUT_OF_BOUNDS` inside `verify_exact_q_bbp_trajectory`, adds `evaluate_kg_b_exact_q`, and wires `KG_B_EXACT_Q` into `KG_B_BENCHMARK` & `overall_pass`; covered by `R5-21..22` and faulty-oracle tests (`test_p400.py:470-507, 560-564`). | **CLOSED** |
| **R1 `P2-1`** | `Spec.lean` `31 + 30 + 21 = 82` theorems match `VerifyAxioms.lean` (`82/82`) and `REPORT.md:18-19, 32` verbatim (`verify_report_parity` PASS). | **CLOSED** |
| **R1 `P2-2`** | `verify_p400.py:106-130` adds `_parse_float_finite` rejecting `1e999`, `-1e999`, `1e-999`, `-1e-999` (`JSON_NONFINITE_FLOAT`, `R5-23`, `test_p400.py:89-102`). | **CLOSED** |
| **R1 `P2-3`** | `verify_p400.py:946-1271` preserves primed names in `_AXIOM_DEP_RE`/`_AXIOM_NONE_RE`, adds character-by-character Lean lexer `_strip_lean_comments_and_strings` + 1:1 `Spec.lean` set match, passes `leanchecker --fresh`, sanitizes `GIT_*`, and adds subprocess timeouts & error wrapping. | **CLOSED** |
| **R1 `P2-4`** | `bbp_early_stop.py:217-304` enforces `max_sweeps >= 1`, `tol > 0`, `BBP_ASYMMETRIC_MATRIX` (`sym_tol`), and post-sweep `BBP_JACOBI_NOT_CONVERGED`. | **CLOSED** |
| **R1 `P2-5`** | `Spec.lean:788-817` drops unused `_hF` and adds `IsUnitLipschitzOnGraph`, `SupportedOnEdges`, and `beckmann_optimal_on_graph_of_tight_dual`; `REPORT.md:53` states graph-wide edge-supported optimality accurately. | **CLOSED** |
| **R1 `P2-6`** | `Spec.lean:1396-1402` and `REPORT.md:65` clarify supercritical monotone decay (`theta >= s`), boundary sticking at `theta = s`, and computational verification of subcritical sticking (`PREREGISTRATION.md` untouched). | **CLOSED** |
| **R1 `P2-7`** | `verify_p400.py:1279-1389, 1737-1746` adds `verify_report_parity` & `--check-report REPORT.md` (verified `3x -I -B` and tested against drifts/duplicate rows at `test_p400.py:835-875`). | **CLOSED** |
| **R1 `P2-8`** | `verify_p400.py:168-211, 334-344, 376-388` adds `_validate_graph_inputs`, `BECKMANN_LENGTH_MISMATCH`, `BECKMANN_MISSING_POTENTIAL`, and `HODGE_NONPOSITIVE_CONDUCTANCE` (`R5-24`). | **CLOSED** |
| **R1 `P2-9`** | `bbp_early_stop.py:46-49` converts `OverflowError` on huge ints (`10**400`) to `BBPGateError` (`test_p400.py:889-894`). | **CLOSED** |
| **R1 `P2-10`** | `verify_p400.py:1397-1412` catches `Exception` in `_expect_refusal` and maps unexpected exceptions to `R5_WRONG_REFUSAL_CODE`. | **CLOSED** |
| **R1 `P2-11`** | `bbp_early_stop.py:346-348` scales negative-eigenvalue clamp by `max(1.0, abs(raw_eigs[0]))`; `bbp_early_stop.py` mutate rate raised from `24.0%` (`12/50`) to `100.0%` (`59/59`). | **CLOSED** |
| **R1 `P2-12`** | `verify_p400.py:1668` gates `overall_pass` on `((not live_lean) or kg_lean_live)` and `REPORT.md:116` reports accurate `~18-20s` static / `~116s` live-lean `--fresh`, `<= 65 MB` RSS (`<= 64,552 KB` observed). | **CLOSED** |

---

## 4. Enumerated R2 Findings (`P0: 0 | P1: 0 | P2: 4`)

### `[P0]` Critical — None

Zero mathematical errors, zero forbidden Lean axioms, zero vacuous theorems, zero fabricated metrics, zero bare `assert`s, and zero clean-room violations across all `82/82` theorems and Python modules.

### `[P1]` Major — None

*(Note on external `P1-1` downgrade to `P2-1`: Blinded external `qwen4-max` raised `P1-1` because `test_p400.py` never calls `run_part_b_lora_benchmark()` / `_run_lora_arm()` / `run_verification()`, inferring from read-only inspection that `REPORT.md:115`'s `100%` `aletheia mutate` claim was unsubstantiated. Router live re-execution confirmed `aletheia mutate --max-mutants 0` mutates trust-path guard statements and boundary conditions across `verify_p400.py` [`90/90` killed, `100.0%`, incl. all `evaluate_kg_b_arms` clauses] and `bbp_early_stop.py` [`59/59` killed, `100.0%`], and `verify_p400.py --live-lean --check-report REPORT.md` matches disk `results.json` bit-identically `3x -I -B`. Thus `KG-R5` and `KG-B` genuinely pass, while the standalone `test_p400.py` integration coverage gap is logged below as `P2-1`.)*

### `[P2]` Minor / Hardening / Docstring Precision (`4` Items)

| ID | File:Lines | Observation & Mechanism | Impact | Suggested Hardening |
|---|---|---|---|---|
| **P2-1** *(Ext. P1-1 downgraded)* | `test_p400.py:765-802, 1139-1147`; `verify_p400.py:747-938` | `test_p400.py` mocks `part_b_lora_benchmark` in its report-parity test (`:769-800`) and never directly invokes `run_part_b_lora_benchmark()`, `_run_lora_arm()`, `_ortho_basis()`, `_student_t_unit_var()`, `_compose_lora_delta()`, `_frob_mse()`, or `run_verification()` (all executed deterministically by `verify_p400.py`, while `aletheia mutate` covers guard sites `90/90`). | Arithmetic changes inside the synthetic LoRA benchmark generator are caught by `verify_p400.py --check-report` / `evaluate_kg_b_arms` rather than standalone `test_p400.py`. | Add an end-to-end test in `test_p400.py` calling `run_part_b_lora_benchmark()` and checking determinism, seeds (`40001..40301`), arm counts (`2+5`), and `evaluate_kg_b_arms`. |
| **P2-2** *(Ext. P2-1)* | `verify_p400.py:883-918` | `evaluate_kg_b_arms(overfit_arms, null_arms)` loops over whatever sequences are passed without checking `len(overfit_arms) == 2`, `len(null_arms) == 5`, or expected arm names/seeds (unlike `evaluate_kg_a`, which asserts `5` instances and `4` cyclic). | Benign in `run_part_b_lora_benchmark` (which constructs all `2+5` arms), but a degenerate empty list would return `kg_b_benchmark_pass=True` if called standalone. | Enforce `require_ok(len(overfit_arms) == 2 and len(null_arms) == 5, ...)` and expected arm names/seeds inside `evaluate_kg_b_arms` (+ corresponding negative tests). |
| **P2-3** *(Ext. P2-2)* | `verify_p400.py:679-682`; `Spec.lean:1401-1402`; `REPORT.md:65` | `verify_exact_q_bbp_trajectory` counts subcritical steps and captures `reabsorb_step` in the `else:` branch without explicitly asserting `rec["lambda_bbp"] == rec["lambda_plus"]` and `rec["left_overlap"] == 0` / `rec["right_overlap"] == 0`. | Holds by construction inside `bbp_exact_q`, but an adversarial/faulty injected `oracle` returning wrong subcritical `lambda_bbp` would not be rejected by `verify_exact_q_bbp_trajectory`. | Add `require_ok(rec["lambda_bbp"] == rec["lambda_plus"] and rec["left_overlap"] == 0 and rec["right_overlap"] == 0, ...)` inside the subcritical branch. |
| **P2-4** *(Ext. P2-3)* | `Spec.lean:1012-1017` | Docstring on `witness_cycle4_strong_duality` (`L1012`) says ``, `1`-Lipschitz``, while the proved proposition (`L1013-1017`) checks `beckmannCost = 4`, `dualValue = 4`, equality, and divergence feasibility without a `IsUnitLipschitz cycle4Phi cycle4OptFlow` conjunct. | `IsUnitLipschitz cycle4Phi cycle4OptFlow` holds trivially by `decide` (and is checked in `verify_p400.py`), so only the docstring overstates the theorem's explicit conjuncts. | Either add `∧ IsUnitLipschitz cycle4Phi cycle4OptFlow` (`by decide`) to `witness_cycle4_strong_duality` or align line `1012` docstring. |
