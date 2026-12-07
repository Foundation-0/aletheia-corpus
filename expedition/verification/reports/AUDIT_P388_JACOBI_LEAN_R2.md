# Blinded External Confirmation Audit Report — `EXP-P388-JACOBI-DFT-LEAN` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/` (`8` files, `4,135` lines, `188,529` B: `90/90` public Pure-`Init` Lean `4.36.0` theorems + `18` `private` theorems in `JacobiDoubling.lean`, `VerifyAxioms.lean`, `verify_jacobi_dft.py`, `results.json`, `REPORT.md`; `Law 4: N0`, clean-room `0` reuse from `license:null` Portal 388)
- **Audit Round:** `R2` (Independent Blinded External Confirmation Audit following R1 remediation receipt `$HOME/Projects/expedition/scratch/FIX_P388_R1_RECEIPT.md`; `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T13:52Z`
- **Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --read-only --scope pure-lean --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/p388_jacobi_dft_audit/r2 --prompt $HOME/.cache/aletheia-snaps/p388_jacobi_dft_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/p388_jacobi_dft_audit/commandcode_r2.log`, `rc=0`, `elapsed=635.1s`, `durationMs=634178`, `9` turns, `20` strictly read-only tool calls [`13 read_file + 7 grep`, `0` shell/write/edit/web/subagent calls], `stopReason=end_turn`, `usage={inputTokens: 712103, outputTokens: 51925, cacheReadTokens: 606592, cacheWriteTokens: 0}`; `prompt_bytes=9945` `prompt_sha256=82e715de1235488d40007f1f5f2d85a537bf73660c889b9ef319f0e016c66cfa`, `raw_log_bytes=266103092` `raw_log_sha256=31bde993478dd199facf7165ba7b8da40677414d65fe322812f4970f5cfe9c79`; extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P388_JACOBI_LEAN_R2_COMMANDCODE.md` [`49` lines, `5,486` B, `sha256=fd49f444b3fb2c704ca9c2a59dc37ec3051abf9c799d319499489e1916541fe1`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt `0` model/vendor/tier/CLI/user strings, `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0`, cleaned + `rmdir` after verdict)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 3`** — **ALL `9/9` R1 findings (`P1-1` + `P2-1..8`) verified `CLOSED`**, zero regressions across `90/90` Lean theorems and `verify_jacobi_dft.py`, and blinded external R2 returned `PASS` with `3` verified minor non-blocking `P2` parity/wording nits)

---

## 1. Audited Target SHA-256 Manifest (`8` Files, `4,135` Lines, `188,529` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `JacobiDoubling.lean` | 1,859 | 92,784 | `8660f908c030d04e15665cf22a94401d732334b2db726497e14000051e1bce46` |
| `VerifyAxioms.lean` | 92 | 4,228 | `7a737629db71856bd313511428b72d84c811dfc29c4adc662837f2f24f1d132f` |
| `lakefile.toml` | 8 | 156 | `ddda055aa46a920c0b3bd0425cfd96fba246880e4a4959b261dc65909d9240ee` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `REPORT.md` | 149 | 13,856 | `a7973c152531c78d0a65660c67b2cec1698391d7dbb5811d8be3f2f2d8018f6f` |
| `results.json` | 500 | 11,408 | `0a529ebece49845c387cf48b9f65269f8e14c52fede01f4436dc24505455ffa2` |
| `verify_jacobi_dft.py` | 1,522 | 65,979 | `13ad237ed4db6509d9e6adfbad5dbca069376f13f8fdc2ece6d6d6d3d1411952` |
| **Snapshot Parity (`diff -rq`)** | 4,135 | 188,529 | `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `0` symlinks) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Isolated `/tmp` Lean `4.36.0` Kernel & Full-Environment Audit:**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `lake build`: **PASS** (`7` jobs, `0` errors, `0` warnings; `lake-manifest.json` has `packages: []`).
  - `lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `90` lines, `stderr_bytes=0`)** — exact 1-to-1 ordered match with all `90` public `theorem`s in `JacobiDoubling.lean` (`EXACT_ORDER_MATCH=True`, `PUB_THMS=90`, `PRIV_THMS=18`): `6` `[]`, `27` `[propext]`, `57` `[propext, Quot.sound]`, **`0` forbidden axioms**.
  - Independent `FullEnvAudit.lean` (`Lean.collectAxioms` across `env.constants.map₁.toList` filtered to `JacobiDoubling.*` and `_private.JacobiDoubling.*`, rejecting any axiom other than `propext` and `Quot.sound`): **`FULL_ENV_TOTAL=506` (`PUB_COUNT=378`, `PRIV_COUNT=128`), `BAD_AXIOMS=0` (`FULL_ENV_RC=0`)**.
  - `lake env leanchecker --fresh JacobiDoubling`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Source keyword hygiene scan (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical.choice|Float|protected |noncomputable `): `0` code uses (`JacobiDoubling.lean:23-24` docstring-only). `/tmp/p388_lean_verify_r2` removed cleanly after run.
- **Zero-Env `3x -I` Python Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - Full `--check-report REPORT.md --show-telemetry` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** `stdout` (`sha256: b63b30219d99819ece66865f373110ec5e5208974e70349860120ef8f4212fa5`), `canonical_sha256=e2317860fb2e00b687853fe52e14bab7456f99ec8e8c040969276f9c00fd30ca`, `REPORT_PARITY_OK tokens=172 sha_hits=2`, live telemetry `rss_mib=22.051` (`<= 100.0 MiB`), `wall_s=0.1189`.
  - Live JSON vs disk `results.json` parity (`--write-json` non-telemetry payload): **`DISK_VS_LIVE_NONTELEMETRY_EXACT_MATCH: True`** (disk telemetry: `22.164 MiB`, `0.1169 s`).
  - Selftest (`--selftest` across `-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** `stdout` (`sha256: ce9976b7ba9bc74722bc363892b03ad49e6179b4bb5d748b7a3175d8d9b2827a`, `canonical_sha256=fbe9d2b663ae9ea1b1b7dfa190bcb7f34bd4367937dc9bdfa51ee9c78a12683c`, `SELFTEST_ERR_BYTES=0 0 0`).
  - Independent adversarial checks (CPU-only):
    - Markdown parser check (`_parse_markdown_tables`): `6` tables (`[8, 2, 8, 5, 8, 5]` rows, `186` total cells), swapped Vieta rows rejected with `[REPORT_VIETA_ROW]`.
    - Worst-case Euler–Maclaurin `k=27` first-omitted-term across `p in {3, 7, 11, 19, 23}`, `a in 1..p-1`: **`1.172171e-88`** at `(p=3, a=1)`, verifying `< 2e-88` (`REPORT.md:129`) and `< 1e-60` (`EM_REMAINDER_BOUND`).
    - Negative controls (`strict_json_loads` rejects `1e999`, `1e-999`, dup keys, `NaN` while accepting `0.0`, `-0.0`, `0e0`; `audit_kernel_ast` classifies `2 * a` as `D=1, shifts=0` and flags `<<` and `~` in `forbidden_ops`): **`UNIT_AST_CHECKS_PASS=True`**.
- **Aletheia Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/p388_jacobi_dft_lean/ --scripts $HOME/Projects/expedition/studies/p388_jacobi_dft_lean/verify_jacobi_dft.py --lean-audit --allow-project-import JacobiDoubling --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`rc=0`, `0` findings)**: `files_scanned=8`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=2`, `lean_findings_count=0`, `lean_notices_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. Round 1 Finding Closure Verification (`9 / 9` Closed)

| R1 ID | R1 Summary | Disposition | R2 Verification Evidence (`File:Lines` + Live Check) |
|---|---|---|---|
| **P1-1** | Analytic `cot^2/csc^2/csc^4` trig sum attribution in Lean vs cleared-denominator binomial identities | **CLOSED** | `JacobiDoubling.lean:16-21, 1309-1322, 1335, 1475-1600`; `REPORT.md:64, 116`. Module header, `shifted_sum_p1`/`p2`, and Section 5 theorems now scope Lean strictly to cleared-denominator combinatorial binomial Vieta/Newton identities, explicitly assigning the analytic trigonometric root-placement bridge and sums to `verify_jacobi_dft.py` §2.4 (`< 1e-42` poly residual, `< 1e-50` sum err). |
| **P2-1** | Substring-only `verify_report_parity` & omitted canonical keys | **CLOSED** | `verify_jacobi_dft.py:1181-1437`. Added `_parse_markdown_tables` enforcing positional row/cell parity across op-count, per-prime Jacobi, R5 numeric counts, Vieta, and Dirichlet tables, plus all `11` canonical payload keys (`L1404-1416`) and `runtime_telemetry` schema/bounds (`L1423-1436`). Swapped Vieta rows rejected live (`[REPORT_VIETA_ROW]`). |
| **P2-2** | `"birational equivalence"` wording on `jacobi_to_weierstrass_cubic` / `weierstrass_cubic_to_jacobi` | **CLOSED** | `JacobiDoubling.lean:11-12, 810-824`; `REPORT.md:47`. Reworded to `"cleared-denominator forward and inverse maps"` with `F_p` round-trip explicitly attributed to Python §2.2. |
| **P2-3** | Cleared-denominator qualification on multi-base hazard bounds & unused `_h1` | **CLOSED** | `JacobiDoubling.lean:15, 1069-1092`; `REPORT.md:58`. Explicitly scoped as cleared-denominator integer inequalities (`(K1-1)*(2*K2) <= (K2-1)*(2*K1)`, `0 <= 2*(K-1) < 2*K`, `K < 2*(K-1)`), noting `_h1` is unused in the cleared form. |
| **P2-4** | Programmatic Euler–Maclaurin remainder bound inside `dec_hurwitz_zeta3` | **CLOSED** | `verify_jacobi_dft.py:935-991`; `REPORT.md:129`. Uses `bern_even[-1]` (`k=27` full / `k=21` selftest) strictly as omitted sentinel (`EM_REMAINDER_BOUND` `< 1e-60`); worst-case `1.172171e-88 < 2e-88` confirmed independently across all `5` target primes, and `REPORT.md:129` states `"empirically certified via 3-way agreement"`. |
| **P2-5** | `cot_sq_full_sum_identity` corollary & `oddChar_B3_div6` arbitrary `χ` notes | **CLOSED** | `JacobiDoubling.lean:1475-1485, 1790-1795`; `REPORT.md:64-65`. Documented `cot_sq_full_sum_identity` as a direct algebraic rewrite of `cot_vieta_e1_exact` and `oddChar_B3_div6` as holding for arbitrary `χ` without oddness. |
| **P2-6** | `REPORT.md:38` `"zero divisions, zero finite-field sampling"` wording | **CLOSED** | `REPORT.md:38` clarified to `"zero division operators or degenerate Z-denominators, and zero finite-field sampling"`. |
| **P2-7** | Stale docstrings/comments & dead `q_seeds` literal in `verify_jacobi_dft.py` | **CLOSED** | `verify_jacobi_dft.py:7, 325-333, 650-666, 992, 1140-1146`. Fixed `8` prime fields, `x != 0, z = 1`, cleaned `q_seeds` (dead literal removed), `80-digit` trig sums, and `b=3` for `p=7`. |
| **P2-8** | `audit_kernel_ast` priority/bitwise ops, `strict_json_loads` float checks, & host RSS note | **CLOSED** | `verify_jacobi_dft.py:139-147, 237-257`; `REPORT.md:147`. `is_const` checked before `is_small`, bitwise/matmul/invert ops added to `forbidden_ops`, `_parse_float` rejects overflow/underflow while permitting `0.0`/`-0.0`/`0e0`, and `REPORT.md:147` notes host-dependent RSS `~21.7–24.4 MiB <= 100.0 MiB`. |

---

## 4. Enumerated R2 Findings

### `[P0]` Critical — None

Zero Lean soundness defects, zero vacuous theorems, zero forbidden axioms (`BAD_AXIOMS=0` across `506` env constants), zero oracle or Euler–Maclaurin arithmetic defects, zero `3x -I` non-determinism, and `0` `audit-check` findings.

### `[P1]` Significant — None

Zero blocking P1 findings remain.

### `[P2]` Minor / Polish (`3` Non-Blocking Items, Verified External)

| ID | File:Lines | Defect Summary & Evidence | Recommended Fix |
|---|---|---|---|
| **P2-1** *(Ext. P2-1)* | `verify_jacobi_dft.py:1259-1279, 1337-1349`; `REPORT.md:75, 101-105` | `verify_report_parity` verifies R5 fault IDs (`col 0`) and numeric counts (`cols 2–4`) plus header parameter token, leaving the R5 `Fault Injected` description column (`col 1`, e.g., `+ c_a * E4 -> - c_a * E4`) and static AST label `op_row0[0]` unchecked against `results.json` or an expected-string map. | Anchor `col 1` of the R5 table (and `op_row0[0]`) to explicit fault-description strings in `results.json` or `verify_report_parity`. |
| **P2-2** *(Ext. P2-2)* | `verify_jacobi_dft.py:1235-1239`; `REPORT.md:95` | `verify_report_parity` appends only `doubled_affine` outputs for `exact_q_cases` (checking `Z3=0` for the 4-torsion case) without checking the corresponding `a`, `x`, `y` inputs from `results.json` (`exact_q_cases[*].{a,x,y}`), so an input drift in `REPORT.md:95` with unchanged output would not trigger a parity failure. | Include `qcase["a"]`, `qcase["x"]`, and `qcase["y"]` tokens in `required_tokens`. |
| **P2-3** *(Ext. P2-3)* | `REPORT.md:58`; `JacobiDoubling.lean:1089-1092` | `REPORT.md:58` writes `"and K >= 3 speedup threshold for (K - 1) / (2K)"`, conflating the hazard expression `(K - 1) / (2K)` with the speedup ratio `K / (2(K - 1)) < 1` (`K < 2(K - 1)`) proved in `multiBase_speedup_strict` (`JacobiDoubling.lean:1089-1092`). | Reword `REPORT.md:58` to `"hazard (K - 1) / (2K) and K >= 3 speedup threshold K / (2(K - 1)) < 1"`. |

---

## 5. Final Sign-Off Summary

- **Closure & Regression Status:** `9/9` R1 findings (`P1-1`, `P2-1..8`) verified **CLOSED** across both blinded external audit and independent router verification; `90/90` public Lean `4.36.0` theorems (`6 [] / 27 [propext] / 57 [propext, Quot.sound]`, `FullEnvAudit` `506` constants `BAD_AXIOMS=0`, `leanchecker --fresh` `RC=0`), `env -u` `3x -I` `--check-report` (`b63b3021...`, `canon=e2317860...`) & `--selftest` (`ce9976b7...`), and `audit-check` (`0` findings, `r4=1/1`, `lean=2/0`) all **PASS**.
- **Final Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 3`** non-blocking polish items).
