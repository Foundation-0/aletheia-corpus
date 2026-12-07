# Blinded 2-Arch H4 Final Sign-Off Audit — `EXP-PC-WSC-V1.1` (R3) & `EXP-PC-WSC-SEQ` (R4)

- **Audit ID:** `AUDIT-PCWSC-FINAL-DEC06`
- **Date (UTC):** `2026-12-06T08:52Z`
- **Auditor:** `council-pcwsc-final` (`#7056`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, study targets untouched read-only)
- **Audited Targets:**
  1. **`studies/pc-wsc-v1/` (`EXP-PC-WSC-V1` / `V1.1` R3):** `26` files (exact `26/26` SHA-256 parity with `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md`, `sha256: 919d66feebee500e989b7a5ef20890b224e3f572ddd41adbf7cc55e0d04a3cea`), `0 .lake/`, `PYCACHE=0`, `ELF=0`.
  2. **`studies/pc-wsc-seq/` (`EXP-PC-WSC-SEQ` R4):** `18` files (exact `18/18` SHA-256 parity with `$HOME/Projects/expedition/scratch/PCWSC_SEQ_DEPTH_RECEIPT.md`, `sha256: 9154f943fb81225808eef5569350548ea22138aea337dc33d04ab33a5f2f93d5`, line-68 typo fixed), `0 .lake/`, `PYCACHE=0`, `ELF=0`.
- **Combined Lean `4.36.0` Status:** **`541/541` literal `[]` axioms** (`275/275` V1 + `266/266` SEQ, unchanged SHAs, **`7/7` `leanchecker --fresh RC=0`**).
- **Separate Study Verdicts:**
  - **`EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`, R3):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 8`)** — `P1-2` (R1 vs R2 provenance) and Tier-1 `P1-1` (`rho*` logging, `5`-pt actuated sweep, `R5-M25`) are **CLOSED**; **one narrow `P1-1` residual** remains on Tier 2a (`pcwsc_real_model.py:764-768` omits `format_rho_star_diagnostic_record`, `artifacts/tier2a_smollm2_results.json` lacks `diagnostic_rho_star_recommendation` / `executed_dense_mode` / `actual_quant_path`, and `pcwsc_verify.py:699,715-720` falls back via `.get("executed_dense_mode", _DENSE_EXECUTED_MODE)`).
  - **`EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`, R4):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 13`)** — All `14/14` tested R3 AST bypasses (`pcwsc_seq_oracle.*` traversal, nested attrs, `**kwargs`/`*args`, `Path.stat`, `json.loads` hooks, `test_r5_m21` `38+3`) and `receipt:68` SHA typo are **CLOSED**; **one `P1-1` AST bypass** caught by Panel B and live-reproduced on host remains via **`str.format` / `format_map` field-name traversal** (`"{0.__globals__[sys].modules[os].environ[HOME]}".format(q_div)` passes `audit_pure_q_ast` and reads `os.environ["HOME"]`).

---

## 1. Host Deterministic Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Study | Gate | Observed Result |
|---|---|---|
| **Both** | **Snapshot & Receipt SHA-256 Parity** | `diff -rq` = `0` across `26/26` V1 + `18/18` SEQ files; V1 receipt `26/26` match; SEQ receipt `18/18` match (`line 68` `pcwsc_seq_verify.py` `d8cf73eb...`, `line 69` `test_pcwsc_seq.py` `5ad1fdc1...` verified 64-hex exact). |
| **V1.1 R3** | **Lean `4.36.0` (`275/275 []`, `4/4 leanchecker`)** | SHAs unchanged (`PCWSCCompositionCert.lean` `d3f27688927a...` `233/233 []`, `smollm2_360m_cert.lean` `adc1d28a2744...` `42/42 []`); `pcwsc_cert_emitter.py` re-emission **`byte_parity=True`**; `lake build RC=0`, **`4/4` `leanchecker --fresh RC=0`**. |
| **V1.1 R3** | **C11 `-O2` & ASan/UBSan** | `gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` (`overhead_ratio=1.006065`, `checksum=4.463620`) & `-fsanitize=address,undefined -fno-sanitize-recover=all` (`overhead_ratio=1.028417`, `checksum=4.463620`): **`2/2 RC=0`, `0 B` stderr**, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`, `0` ELFs retained. |
| **V1.1 R3** | **`3x -I` Parity, UT+R5 & `80/80` Certs** | `-I -B`, `-I -O -B`, `-I -B -W error`: `pcwsc_oracle.py` **`3/3 RC=0` `0 B` err** (`037c2560c9ec...`); `pcwsc_verify.py --check` **`3/3 RC=0` `0 B` err** (`355f6d786978...`); `test_pcwsc.py` **`3/3 RC=0`** (`Ran 9 tests in 0.449s` + `25/25` R5 `OK`); `80/80` exact-$\mathbb{Q}$ certs hold (`48` T1 + `32` T2a, `eval_peeking=False`, `ulp_padding_applied=False`, manifest `emp_drift_f` vs `per_layer_benign_mse` `max_diff=0.0`); `5`-pt actuated sweep (`3` `prune_plus_hi` `29/16 <= 9/4` + `2` `full_quant_feistel` `9/4`, `5/5` win `X_test`). |
| **SEQ R4** | **Lean `4.36.0` (`266/266 []`, `3/3 leanchecker`)** | SHAs unchanged (`PCWSCSeqDepthCert.lean` `27e84e0cf0b9...` `237/237 []`, `smollm2_seq_depth_cert.lean` `01ae56256e5a...` `29/29 []`); `pcwsc_seq_cert_emitter.py` `3x -I` (`080a1229a0a6...`) **`byte_parity=True`**; `lake build RC=0`, **`3/3` `leanchecker --fresh RC=0`**. |
| **SEQ R4** | **`3x -I` Parity, `--study-dir` & UT+R5** | `-I -B`, `-I -O -B`, `-I -B -W error`: `pcwsc_seq_oracle.py` **`3/3 RC=0` `0 B` err** (`c22de25486ff...`); `pcwsc_seq_verify.py --static-lean` **`3/3 RC=0`** (`47d796a77a3a...`, `--write` refused `RC=1 [STATIC_WRITE_FORBIDDEN]`); `pcwsc_seq_verify.py --check` **`3/3 RC=0` `0 B` err** (`8098c8ecf469...`, `payload_sha256=7dbb84f5...`); `--study-dir <RO_SNAP> --check` **`RC=0` `0 B` err** (`8098c8ecf469...`); `test_pcwsc_seq.py` **`3/3 RC=0` `0 B` stdout** (`Ran 28 tests in 1.590s` `OK`); `14/14` R3 AST probes blocked, `2/2` `str.format` probes bypassed. |
| **Both** | **`aletheia audit-check` & Snapshot Cleanup** | **`PASS` on `studies/pc-wsc-v1/`** (`26/26`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `bare_assert=0`); **`PASS` on `studies/pc-wsc-seq/`** (`18/18`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `bare_assert=0`); **`PASS` on report, critiques, and `audit_log_tail.md`**; **`SNAP_GONE=1`**. |

---

## 2. Blinded Multi-Architecture Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry & Prompt Hygiene | Raw Verdicts | Host Council Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 480`, `110.0s`, `rc=0`, `9` assistant turns, `52` `read_file` mentions (`1` denied `bash`), `387,890 B` raw (`9e4d788d...`) / `6,023 B` extracted (`7d1c1906...`), `homing=ORBITING p_fail=0.17 score=+0.65` | **V1.1 R3:** `PASS` (`0\|0\|1`)<br>**SEQ R4:** `PASS` (`0\|0\|1`) | Verified Tier-1 `rho*` + `5`-pt actuated sweep, `P1-2` provenance, R3 `test_r5_m21`, and `receipt:68`. Missed Tier-2a `rho*` `.get()` fallback (`P1-1` V1) and `str.format` traversal (`P1-1` SEQ). `S1-F1` out-of-snapshot audit reports dismissed (verified on host). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `193.0s`, `rc=0`, `24,143 B` (`265` lines, `514fe8f9...`), `homing=ORBITING p_fail=0.22 score=+0.56` | **V1.1 R3:** `FIX_REQUIRED` (`0\|1\|3`)<br>**SEQ R4:** `FIX_REQUIRED` (`0\|1\|2`) | **Confirmed BOTH `P1`s on host:** Tier-2a `pcwsc_real_model.py` / `tier2a_smollm2_results.json` missing `executed_dense_mode` + `.get()` fail-open fallback (`P1-S1-1`), and `str.format` traversal passing `audit_pure_q_ast` (`P1-S2-1`). Confirmed `P2-S1-1` (verified `0/40` `alpha_hi` clamp hits on disk), `P2-S1-2`, `P2-S1-3`, `P2-S2-1`, `P2-S2-2`. |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14.8` | Zero-banned-token prompt (`c41317b4...`), `541/541 []` Lean, `7/7` `leanchecker --fresh RC=0`, C11 ASan/UBSan, `3x -I` across both studies, `audit-check PASS`, `SNAP_GONE=1` | **V1.1 R3:** **`FIX_REQUIRED` (`0\|1\|8`)**<br>**SEQ R4:** **`FIX_REQUIRED` (`0\|1\|13`)** | **Zero `P0` defects in either study; 1 surgical `$0`-CPU `P1` remains per study (`P1-1` T2a `rho*` provenance/schema on V1; `P1-1` `str.format` AST lock on SEQ).** |

Verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_FINAL_CRITIQUES.md` (`sha256: 80731f16408e29af8564340452ac6397a6ea0b1ce933697bae76753b5c3f73a8`).

---

## 3. Study 1 Adjudication — `EXP-PC-WSC-V1.1` R3 (`studies/pc-wsc-v1/`)

### R2 P1 Closure Matrix (`1/2 CLOSED`, `1/2 PARTIAL`)
1. **`R2 P1-1` (`rho*` Diagnostic vs Actuated Crossover) — PARTIAL (Tier-1 CLOSED, Tier-2a Schema/Verifier Fallback Open):**
   - **Tier-1 Closed:** `pcwsc_lab.py:430-440`, `pcwsc_compiler.py:251-267,537-654`, `pcwsc_verify.py:548-686`, and `test_pcwsc.py:736-757` (`R5-M25`) genuinely separate post-hoc `diagnostic_rho_star_recommendation` (`24/24 prune_plus_hi`) from `executed_dense_mode=full_quant_feistel` (`actual_quant_path=had163_actgram_ef_feistel_dense`), execute the `5`-pt actuated multi-block sweep (`3/5 prune_plus_hi` at `29/16 <= 9/4` bpw with exact `0.0` tail + `128b` counted block mask; `2/5 full_quant_feistel` at `9/4` bpw; `executed_mode == selected_branch`; `5/5` beat rejected on `X_test`), and enforce fail-closed verification.
   - **Tier-2a Open (`P1-1` below):** See Blocking Finding #1.
2. **`R2 P1-2` (R1 vs R2 Baseline Provenance) — CLOSED:**
   - `PREREG_AMENDMENT_V1_1.md:27-31`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md:42`, `pcwsc_verify.py:1117-1140,1423`, and `PCWSC_V1_ENGINE_RECEIPT.md:52` cleanly distinguish the `2026-12-06T06:15Z` R1 pre-fix baseline (`N_CAL=192`: `0.4058/0.6204`, `0.5554/0.6344`, `+0.1757/+0.3337`, `A4 PPL=174.253`, `A8=79.530`) from the R2 re-run (`N_CAL=512=8K`: `0.4048/0.6176`, `0.5471/0.6339`, `+0.1055/+0.2784`, `A4 PPL=179.754`, `A8=78.437`). Zero conflicting unlabeled figures remain.

### Blocking `P1` (`1`) — `pc-wsc-v1/` R3
1. **`P1-1` (Panel B `P1-S1-1` — Host-Verified): Tier-2a producer does not log `executed_dense_mode` / `diagnostic_rho_star_recommendation`, and `pcwsc_verify.py` fails open with `.get()` defaults.**
   - **Evidence:** `pcwsc_real_model.py:764-768` appends raw `compute_rho_star_decision(...)` (which returns only `alpha_lo_cal`, `alpha_hi_cal`, `rho_star`, `rho_layer_tail50`, `selected_branch`) without calling `format_rho_star_diagnostic_record(...)`. Direct artifact inspection of `artifacts/tier2a_smollm2_results.json` confirms `rho_star_layers[0..7]` contain **only** those 5 keys (all `16/16` `"selected_branch": "full_quant_feistel"`), and `operator_scope` / `by_bitwidth["*bit"]["arms"]["A8"]` omit `executed_dense_mode` and `actual_quant_path`. Meanwhile, `pcwsc_verify.py:699,715-720` reads `diag = rec.get("diagnostic_rho_star_recommendation", rec.get("selected_branch"))` and `exec_m = rec.get("executed_dense_mode", _DENSE_EXECUTED_MODE)` (defaulting `executed_dense_mode` when absent!) and rejects `diag != exec_m`, while `PREREG_AMENDMENT_V1_1.md:60`, `STAGE1_REPORT.md:41`, and `PCWSC_V1_ENGINE_RECEIPT.md:51` state Tier-2a dense arms explicitly log `executed_dense_mode=full_quant_feistel`.
   - **Required Minimal Fix (`$0` CPU):** Update `pcwsc_real_model.py:764-768` (plus `operator_scope` / `by_bitwidth` arm metadata) to log `format_rho_star_diagnostic_record(compute_rho_star_decision(...), executed_dense_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH)` and re-run CPU Tier-2a (`~175s`) OR explicitly patch `pcwsc_real_model.py` + replace `.get(..., _DENSE_EXECUTED_MODE)` in `pcwsc_verify.py:699,715-720` with strict required keys (recording `diagnostic_matches_executed = (diag == exec_m)` without silently inventing missing fields) and add a missing-key T2 mutant to `R5-M25`.

### Non-Blocking `P2` (`8` Total) — `pc-wsc-v1/` R3
1. **`P2-1`..`P2-6` (Carried from R2 `AUDIT_PCWSC_V1_R2_DEC06.md`):** `PARTIAL_FRAGILE` explanatory wording (`P2-1`); `max_biased_weight` copied from quantizer (`P2-2`); `audit_lean_source_static` regex & `audit_pure_q_oracle_ast` attr/string hardening — refined by Panel B `P2-S1-2`, confirming `"{0.__globals__}".format(f)` passes `audit_pure_q_oracle_ast` (`P2-3`); R5 synthetic fixture vs real artifact mutations (`P2-4`); `MALLOC_ARENA_MAX=2` env-var claim & external `1a965027` JSON (`P2-5`); universal `∀ s < 2^32` Lean proof (`P2-6`).
2. **`P2-7` (Panel B `P2-S1-1`):** `pcwsc_verify.py:599-608,641-646` checks `rho_layer < rho_star` without re-deriving `rho_star == (alpha_lo_cal - alpha_hi_cal) / (1 - alpha_lo_cal)` from `alpha_lo_cal`/`alpha_hi_cal`, and `pcwsc_compiler.py:230` clamps `alpha_hi <= 0.999999 * alpha_lo`. *(Host check confirmed `0` formula discrepancies across all `24` T1 + `16` T2a rows and `0/40` `alpha_hi` clamp triggers on disk.)*
3. **`P2-8` (Panel B `P2-S1-3`):** `test_pcwsc.py:512` docstring reads `"Execute 24 domain-valid R5"` while `EXPECTED_R5_MUTANTS = 25` (`:75`).
- *(Dismissed Panel A `S1-F1`: `AUDIT_PCWSC_V1_DEC05.md` and `AUDIT_PCWSC_V1_R2_DEC06.md` exist in `$HOME/Projects/expedition/verification/reports/` outside the read-only study snapshot.)*

---

## 4. Study 2 Adjudication — `EXP-PC-WSC-SEQ` R4 (`studies/pc-wsc-seq/`)

### R3 P1 Closure Matrix (`1/1 PARTIAL`: Receipt Fixed, `14/14` Prior Vectors Blocked, `str.format` Traversal Open)
- **`PCWSC_SEQ_DEPTH_RECEIPT.md:68` SHA-256 Typo — CLOSED:** Line `68` (`pcwsc_seq_verify.py`: `d8cf73eb...`) and line `69` (`test_pcwsc_seq.py`: `5ad1fdc15e5b1e88805a2c4e260a7ccd3678a128fa54d9ffd0a191d861404f70`) match all `18/18` study files byte-for-byte.
- **`R3 P1-1` (`audit_pure_q_ast`) — PARTIAL (`P1-1` below):** All `38` R3 bypasses in `test_r5_m21` (`test_pcwsc_seq.py:777-840`) and `14/14` live host probes (`pcwsc_seq_oracle.json.loads`, `pcwsc_seq_oracle.sys.modules`, `os.system`, `subprocess.run(**kw)`, `Path.stat`, `Path.resolve().stat()`, `Path.parent.stat()`, `json.loads(parse_float=float)`, `as os` shadow, `x.a.b` nested attrs, `Fraction.from_float`, `os.stat`, `g().stat()`, `(p := Path('.')).stat()`) are **BLOCKED** cleanly. However, `str.format` / `format_map` attribute traversal remains open.

### Blocking `P1` (`1`) — `pc-wsc-seq/` R4
1. **`P1-1` (Panel B `P1-S2-1` — Live Host-Reproduced): `str.format` / `format_map` field-name traversal defeats `audit_pure_q_ast` dunder, `sys.modules`, and `os.environ` locks.**
   - **Evidence:** `pcwsc_seq_verify.py:150-178,1281-1282,1353-1359` omits `"format"` and `"format_map"` from `Q_BANNED_ATTRS` / `Q_BANNED_BUILTINS` and performs no format-string inspection on `ast.Constant` strings.
   - **Live Host Reproduction:**
     - `from pcwsc_seq_oracle import q_div; X = "{0.__globals__[sys].modules[os].environ[HOME]}".format(q_div)` -> `audit_pure_q_ast(..., profile="emitter")` returns **`pure_q_ast_ok = True`** and live evaluation reads `os.environ["HOME"]`.
     - `def f(): return 1; X = "{0.__globals__}".format(f)` -> `audit_pure_q_ast(..., profile="oracle")` returns **`pure_q_ast_ok = True`**.
     - *(Shipped `pcwsc_seq_oracle.py` and `pcwsc_seq_cert_emitter.py` contain zero `.format` / `.format_map` calls.)*
   - **Required Minimal Fix:** Add `"format"` and `"format_map"` to `Q_BANNED_ATTRS` and `"format"` to `Q_BANNED_BUILTINS` (and optionally check `ast.FormattedValue` / `ast.Mod` string formatting), plus add `str.format`/`format_map` regression probes to `test_r5_m21` in `test_pcwsc_seq.py`.

### Non-Blocking `P2` (`13` Total) — `pc-wsc-seq/` R4
1. **`P2-1`..`P2-11` (Carried unchanged from R3 `AUDIT_PCWSC_SEQ_R3_DEC06.md`):** Synthetic OOD `0/10` / `L16` `3.926x..4.271x` omission (`P2-1`), `L=4` `depth>=8` exclusion (`P2-2`), stale docstrings / hard-coded strings (`P2-3`), trivial cal triangle (`P2-4`), unconditioned `median_slack_within_3x` (`P2-5`), line-based TOML parser (`P2-6`), underscore/bare-`ValueError`/`-0` coercion (`P2-7`), carried R1 notes (`P2-8`), `_get_default_oracle` `sys.modules` cache & `audit_lake_config` `oracle_mod` (`P2-9`), synthetic JSON `depth`/`num_seeds` trust (`P2-10`), separate `read_text` vs `exec_module` (`P2-11`).
2. **`P2-12` (Panel B `P2-S2-1`):** `AST_SHELL_EXEC` (`pcwsc_seq_verify.py:1514-1523`) restricts `subprocess.run` arg count (`1` positional) and kwargs (`shell` banned), without validating the `argv[0]` executable name (emitter only requires `lake`/`lean`/`leanchecker`).
3. **`P2-13` (Panel B `P2-S2-2`):** `STAGE1_REPORT.md:62-63` (`pcwsc_seq_verify.py:2408-2409`) labels `payload_sha256` (`6ece5140...`, `c312b8d0...`) as `sha256`, whereas `PCWSC_SEQ_DEPTH_RECEIPT.md:62-63` lists file SHA-256 (`b236a8aa...`, `2f200a76...`) with `payload_sha256` in parens.

---

## 5. Final Sign-Off Disposition

- **`EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/` R3):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 8`)** — Close `P1-1` Tier-2a `rho*` provenance/schema + strict verifier check in `pcwsc_real_model.py` / `pcwsc_verify.py`.
- **`EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/` R4):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 13`)** — Ban `format`/`format_map` in `pcwsc_seq_verify.py` `audit_pure_q_ast` + add `test_r5_m21` regressions.
- **Verified Invariants:** `0` `P0` defects across both studies, `541/541 []` Pure-`Init` Lean `4.36.0`, `7/7` `leanchecker --fresh RC=0`, C11 `-O2` & ASan/UBSan `RC=0`, `3x -I` bit-exactness across all scripts, `aletheia audit-check PASS`, `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`, `ELF=0`.
