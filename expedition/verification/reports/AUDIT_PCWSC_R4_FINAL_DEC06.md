# Blinded 2-Arch H4 Final Sign-Off Audit — `EXP-PC-WSC-V1.1` (R4) & `EXP-PC-WSC-SEQ` (R5)

- **Audit ID:** `AUDIT-PCWSC-R4-FINAL-DEC06`
- **Date (UTC):** `2026-12-06T09:46Z`
- **Auditor:** `council-pcwsc-r4` (`#7070`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, study targets untouched read-only)
- **Audited Targets & Receipt Parity:**
  1. **`$HOME/Projects/expedition/studies/pc-wsc-v1/` (`EXP-PC-WSC-V1.1` R4):** `26/26` `SHA256SUMS` (`d36abb086dd822a1e915c866df046671e9d34569fcf06446dcdcda431bbff5cb`) `OK`, exact parity with `$HOME/Projects/expedition/scratch/PCWSC_SURGICAL_P1_RECEIPT.md` (`sha256: 6e1c88321bc337329b383bce4f1edab1f0b6c61fd5538abbfd4b68366e96b5b2`), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path literals.
  2. **`$HOME/Projects/expedition/studies/pc-wsc-seq/` (`EXP-PC-WSC-SEQ` R5):** `18/18` `SHA256SUMS` (`94056ba70aeebb3bbf0bb3700189758ce66cc4fce52a06cf4525b2cebb0c73fc`) `OK`, exact parity with `PCWSC_SURGICAL_P1_RECEIPT.md`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path literals.
- **Combined Lean `4.36.0` Status:** **`541/541` literal `[]` axioms** (`275/275` V1 + `266/266` SEQ, unchanged `.lean` SHAs, **`7/7` `leanchecker --fresh RC=0`**).
- **Separate Study Verdicts:**
  - **`EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`, R4):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 11`)** — R3 `P1-1` (Tier-2a `rho*` / `executed_dense_mode` emission + strict verifier check + `R5-M26`) and R3 `P2-8` are **CLOSED** with zero regressions (`16/16` Tier-2a rows emitted and verified, `10/10 x 3` UT + `27/27` R5). However, Panel B (`hermes`) found and host testing live-reproduced **one `P1` AST sandbox gap** (`P1-1`): `audit_pure_q_oracle_ast` (`pcwsc_verify.py:82,102,430,444-450`) explicitly allows `import json`, `from json import loads`, and `.loads()` in `_ORACLE_ALLOWED_ATTR_CALLS` **without** requiring `parse_float`/`parse_constant` hooks, so `import json; X = json.loads("1.5")` and `json.loads("NaN")` pass the AST audit cleanly and construct live Python `float` values at runtime (violating `"AST-verified zero floats"` in `STAGE1_REPORT.md:46`, `pcwsc_verify.py:373`, and `STAGE1_VERDICT.json`). Shipped `pcwsc_oracle.py` (`0e09590a`) is clean, so no numeric result is invalidated (`P1`, not `P0`).
  - **`EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`, R5):** **`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 15`)** — R4 `P1-1` (`str.format`/`format_map`/`Formatter` AST bypass lock + strict `Q_ORACLE_ALLOWED_ATTR_CALLS` / `Q_EMITTER_ALLOWED_ATTR_CALLS` allowlist + `test_r5_m21` `57` bad + `4` good regressions) is **CLOSED** with zero regressions across both external reviewers and host adversarial probes (`0` float constructors, `0` `ast.Div`, `0` secret/env leaks, `28/28 x 3` tests `OK`, `3x -I` bit-exact, `aletheia audit-check PASS`).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Study | Gate | Observed Result |
|---|---|---|
| **Both** | **Snapshot & Digest Integrity** | `sha256sum -c SHA256SUMS`: V1 `26/26 OK`, SEQ `18/18 OK`; `diff -rq` vs read-only snapshot = `0` across all `27 + 19` files; `0` `/home/<user>` literals; `PYCACHE=0`, `0 .lake/`, `ELF=0`. |
| **V1.1 R4** | **Lean `4.36.0` (`275/275 []`, `4/4 leanchecker`)** | `PCWSCCompositionCert.lean` (`d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581`, `233/233 []`) + `smollm2_360m_cert.lean` (`adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23`, `42/42 []`); `pcwsc_cert_emitter.py` re-emission `match=True`; direct temp `lake build` (`0w`) + `VerifyAxioms` + **`4/4` `lake env leanchecker --fresh RC=0`**. |
| **V1.1 R4** | **C11 `-O2` & ASan/UBSan** | `gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` (`overhead_ratio=1.154004`, `checksum=4.463620`) & `-fsanitize=address,undefined -fno-sanitize-recover=all` (`overhead_ratio=0.999532`, `checksum=4.463620`): **`2/2 RC=0`, `0 B` stderr**, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`, temp ELFs deleted (`ELF=0`). |
| **V1.1 R4** | **`3x -I` Parity, UT+R5 & T2a JSON** | `-I -B`, `-I -O -B`, `-I -B -W error` (via `.venvs/aletheia-gpu/bin/python3` for torch/numpy scripts, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`): `pcwsc_oracle.py` **`3/3 RC=0` `0 B` err** (`037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb`); `pcwsc_verify.py --check` **`3/3 RC=0` `0 B` err** (`f12650f419ec218ddbbaf94453b23b2fcbdb685dc9e50f26c4bf7db0337ea657`, `--static-lean --emit` refused `RC=1 [STATIC_EMIT_FORBIDDEN]`, `--static-lean --check` refused `RC=1 [VERDICT_PARITY_FAIL]`); `test_pcwsc.py` **`3/3 RC=0`** (`10` tests `OK` + `27/27` R5); `tier2a_smollm2_results.json` (`28b23b2c...`, `wall=156.59s`, `peak_rss=2402.98 MiB < 2560 MiB`) `16/16` `rho_star_layers` match executed mode. |
| **SEQ R5** | **Lean `4.36.0` (`266/266 []`, `3/3 leanchecker`)** | `PCWSCSeqDepthCert.lean` (`27e84e0cf0b95e76b643fae4b3f7a11a88d9212f6c7530122a581170c65302ae`, `237/237 []`) + `smollm2_seq_depth_cert.lean` (`01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`, `29/29 []`); `pcwsc_seq_cert_emitter.py` `3x -I` (`01ae56256e5a...`) **`disk_match=True`**; direct temp `lake build` (`0w`) + `VerifyAxioms` + **`3/3` `lake env leanchecker --fresh RC=0`**. |
| **SEQ R5** | **`3x -I` Parity, `--study-dir` & UT+R5** | `-I -B`, `-I -O -B`, `-I -B -W error`: `pcwsc_seq_oracle.py` **`3/3 RC=0` `0 B` err** (`c22de25486ff4cf4cef122fcfcd1ac09382a92842d4ceea29940a7a87b1a2af9`); `pcwsc_seq_verify.py --static-lean` **`3/3 RC=0` `0 B` err** (`9e7a78bfa78c5febc6248e18d1d46f74083a3ac5c1d04b67e7fe8d0856525f2c`, `--static-lean --write` refused `RC=1 [STATIC_WRITE_FORBIDDEN]`, `--static-lean --check` refused `RC=1 [VERDICT_PARITY_MISMATCH]`); `pcwsc_seq_verify.py --check` **`3/3 RC=0` `0 B` err** (`9fd492bb8853469a045376f8b03915a8b5a7f3f052fa2a33c4ae3b82157f142c`) == RO `--study-dir` (`9fd492bb8853...`); `test_pcwsc_seq.py` **`3/3 RC=0`** (`Ran 28 tests OK`, `0` warnings; `test_r5_m21` `57` bad + `4` good). |
| **Both** | **`aletheia audit-check` & Snapshot Cleanup** | **`PASS` on `studies/pc-wsc-v1/`** (`27` files, `8` py, `8` json, `3` lean, `0` findings/notices); **`PASS` on `studies/pc-wsc-seq/`** (`19` files, `6` py, `4` json, `3` lean, `2` axiom logs, `0` findings/notices); **`PASS` on report, critiques, and `AUDIT_LOG` tail**; **`SNAP_GONE=1`**. |

---

## 2. Blinded Multi-Architecture Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry & Prompt Hygiene | Raw Verdicts | Host Council Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `67.1s`, `rc=0`, `6` turns, `52` `read_file` mentions (`1` denied `bash`), raw `236,750 B` (`2539cbf8...`), extracted `6,760 B` (`59`L, `350a2a36...`), `homing=ORBITING p_fail=0.18 score=+0.65` | **V1.1 R4:** `PASS` (`0\|0\|2`)<br>**SEQ R5:** `PASS` (`0\|0\|3`) | Confirmed R3 `P1-1` T2a closure, `R5-M26`/`M27`, SEQ `test_r5_m21` (`57+4`), and AST formatting bans. Missed unguarded `json.loads` float escape in V1 `audit_pure_q_oracle_ast`. Raised valid `P2`s (`rho_star` re-derivation, `%`-var, dynamic f-spec, `argv[0]`). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 600`, `170.6s`, `rc=0`, `14,418 B` (`154`L, `37cabc97...`), `homing=ORBITING p_fail=0.21 score=+0.58` | **V1.1 R4:** `FIX_REQUIRED` (`0\|1\|5`)<br>**SEQ R5:** `PASS` (`0\|0\|6`) | **Confirmed V1 `P1-1` on host:** unguarded `json.loads("1.5")` passes `audit_pure_q_oracle_ast` (`pcwsc_verify.py:82,102,430,444-450`). Confirmed `P2`s on both studies (`"nan"` string coercion, `STAGE1_REPORT.md:17` `+0.0816` wording, `sorryAx`, hardcoded `"39/16"`/`"0 uncounted"` literals). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14.8` | Clean prompt (`1c4596a4...`, `9,610 B`, `BANNED_HITS=[]`), `541/541 []` Lean, `7/7 leanchecker RC=0`, C11 ASan/UBSan, `3x -I` across both studies, live AST repros, `audit-check PASS`, `SNAP_GONE=1` | **V1.1 R4:** **`FIX_REQUIRED` (`0\|1\|11`)**<br>**SEQ R5:** **`BLINDED_PASS` (`0\|0\|15`)** | **Zero `P0` defects in either study. Study 2 (`pc-wsc-seq/` R5) passes blinded sign-off cleanly (`0\|0\|15`). Study 1 (`pc-wsc-v1/` R4) requires one `$0`-CPU surgical `P1` fix locking `json.loads` hooks in `audit_pure_q_oracle_ast`.** |

Verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_R4_CRITIQUES.md` (`sha256: 77dd4371c176c266f2777c91845de0ff9ead17e3a028078403c73a8168131a69`).

---

## 3. Study 1 Adjudication — `EXP-PC-WSC-V1.1` R4 (`studies/pc-wsc-v1/`)

### Prior Defect Closure (`R3 P1-1` & `R3 P2-8` — CLOSED, `0` Regressions)
- **`R3 P1-1` (Tier-2a `rho*` / `executed_dense_mode` provenance & strict verifier) — CLOSED:** `pcwsc_real_model.py:766-779` wraps Tier-2a `rho_star_layers` (`A8`, `A8_dual`) in `format_rho_star_diagnostic_record(..., executed_dense_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH)`; `:844-847` emits `executed_mode` & `actual_quant_path` on `by_bitwidth["2bit"|"3bit"]["arms"]["A8"|"A8_dual"]`; `:960-962` emits `a8_executed_dense_mode`, `a8_actual_quant_path`, and `rho_star_main_arm_role` in `operator_scope`. Direct inspection of `artifacts/tier2a_smollm2_results.json` (`28b23b2c...`, `wall=156.59s`, `peak_rss=2402.98 MiB`) confirms `16/16` Tier-2a records populate all required fields (`diagnostic_matches_executed=True`, zero `selected_branch`). `pcwsc_verify.py:728-855` enforces strict membership checks (`_req_t2_keys`) with zero Tier-2a `.get()` fallbacks, and `test_pcwsc.py:772-827,1015-1051` enforces `EXPECTED_R5_MUTANTS = 27` (`R5-M26`, `R5-M27`, `test_tier2a_executed_dense_mode_fail_closed_and_honest_divergence`).
- **`R3 P2-8` (`test_pcwsc.py` docstring count) — CLOSED:** `test_pcwsc.py:526` updated to `"Execute 27 domain-valid R5 planted-fault mutants..."`.

### Blocking `P1` (`1`) — `pc-wsc-v1/` R4
1. **`P1-1` (Panel B `P1-1` — Live Host-Reproduced): `audit_pure_q_oracle_ast` (`pcwsc_verify.py:82,102,430,444-450`) allows unguarded `json.loads` without `parse_float`/`parse_constant`, allowing Python `float`/`NaN`/`Inf` construction in `pcwsc_oracle.py`.**
   - **Evidence:** `_ORACLE_ALLOWED_IMPORTS` (`L82`) permits `json`, `ImportFrom` (`L430`) permits `from json import loads`, and `_ORACLE_ALLOWED_ATTR_CALLS` (`L102`) permits `.loads()`, while `audit_pure_q_oracle_ast` performs **zero** validation of `json.loads` call arguments or direct-call usage (unlike Study 2's `_is_allowed_json_loads_call`).
   - **Live Host Reproduction:**
     - `import json; X = json.loads("1.5")` -> `audit_pure_q_oracle_ast(ast.parse(...))` **PASSES** and constructs `<class 'float'>` (`1.5`)!
     - `import json; X = json.loads("NaN")` -> **PASSES** (`float('nan')`)!
     - `from json import loads; X = loads("1.5")` -> **PASSES** (`1.5`, `float`)!
     - *(Shipped `pcwsc_oracle.py` `0e09590a...` calls `json.loads` only inside `strict_json_loads_exact` at `L109-116` with `_parse_exact_q_decimal` + `parse_constant` + `_no_dup_pairs_hook`, so no existing numerical output is tainted.)*
   - **Required Minimal Fix (`$0` CPU):** Update `pcwsc_verify.py` `audit_pure_q_oracle_ast` to require `json.loads` (and `from json import loads`) to be called directly with no `*args`/`**kwargs` and exact `parse_float=_parse_exact_q_decimal` + `parse_constant` hook (rejecting `parse_int` and bare references to `json.loads`), plus add `json.loads("1.5")` / `json.loads("NaN")` negative controls to `test_pcwsc.py`.

### Non-Blocking `P2` (`11` Total) — `pc-wsc-v1/` R4
1. **`P2-1`..`P2-6` (Carried from R2/R3 `AUDIT_PCWSC_FINAL_DEC06.md`):** `PARTIAL_FRAGILE` wording (`P2-1`); `max_biased_weight` copied from quantizer (`P2-2`); remaining `audit_lean_source_static` / `audit_pure_q_oracle_ast` hardening (`Fraction(1,2)**2`, nested/control-flow `AST_DUP_DEF`, `P2-3`); R5 synthetic fixture vs real artifact mutations (`P2-4`); `MALLOC_ARENA_MAX=2` / `1a965027` provenance (`P2-5`); universal `∀ s < 2^32` Lean proof (`P2-6`).
2. **`P2-7` (Carried R3 `P2-7`; Panel A `P2-1` & Panel B `P2-1`):** `pcwsc_verify.py:639-648,812-821` does not re-derive `rho_star == (alpha_lo_cal - alpha_hi_cal) / (1 - alpha_lo_cal)`, and `_req_t2_keys` (`L774-781`) omits `alpha_lo_cal`/`alpha_hi_cal` (`0` discrepancies observed on disk).
3. **`P2-8` (Panel B `P2-2` — Host-Confirmed):** `float(...)` coercion (`pcwsc_verify.py:641,683,814`) accepts JSON string `"nan"`/`bool` in synthetic/T2a `rho*` records (`_verify_rho_star_mode_consistency(t1_min, t2_min)` returned `True` with `"rho_layer_tail50": "nan"`).
4. **`P2-9` (Panel B `P2-3`):** Residual `.get()` calls in T1 `_verify_rho_star_mode_consistency` (`pcwsc_verify.py:590,599,607,615`; still fail-closed because `None`/`[]` fails `require_ok`).
5. **`P2-10` (Panel B `P2-4` — Host-Confirmed):** `STAGE1_REPORT.md:17` (`pcwsc_verify.py:1512`) reads `"and T2a 2-bit collapsed A4 artifact (+0.0816 tracking A3=+0.0651 vs A4=+0.2784)"`, where `+0.0816` is `A8_dual`'s target gain (`L54`), not `A4`'s.
6. **`P2-11` (Panel B `P2-5` & Panel A `P2-2`):** Defense-in-depth static gaps: `sorryAx` escapes `\bsorry\b` in `_FORBIDDEN_LEAN_TOKENS` (`pcwsc_verify.py:280-285`; caught live by `#print axioms`), and non-Constant `%` `s = "%f"; X = s % 1` / dynamic `f"{x:{s}}"` pass `L403-414` (string output only).

---

## 4. Study 2 Adjudication — `EXP-PC-WSC-SEQ` R5 (`studies/pc-wsc-seq/`)

### Prior Defect Closure (`R4 P1-1` — CLOSED, `0` Regressions)
- **`R4 P1-1` (`audit_pure_q_ast` `str.format` / `format_map` & strict attr-call allowlist) — CLOSED:** `pcwsc_seq_verify.py:150-179,229-249,1303-1317,1530-1539` enforces strict profile-scoped `Q_ORACLE_ALLOWED_ATTR_CALLS` / `Q_EMITTER_ALLOWED_ATTR_CALLS` across every `ast.Call` over `ast.Attribute`, bans `format`, `format_map`, `vformat`, `get_field`, `get_value`, `Formatter`, and `Template` in `Q_BANNED_ATTRS`/`Q_BANNED_BUILTINS`, and bans literal `%` formatting and float f-string specifiers. `test_pcwsc_seq.py:777-861` (`test_r5_m21`) passes `57` bad + `4` good AST probes (`28/28 x 3` `OK`).

### Host + Panel Adversarial AST Escape Matrix (`pcwsc_seq_verify.py:948-1597`)
| Probe Vector | Profile | Observed Result | Line / Reason |
|---|---|---|---|
| `import json; json.loads("1.5")` | `oracle` | **BLOCKED** | `[AST_BANNED_ATTR]` (`L1541-1546`) |
| `str.format`, `format_map`, `format()`, `Formatter` | `oracle`, `emitter` | **BLOCKED** | `Q_BANNED_ATTRS`/`Q_BANNED_BUILTINS` (`L155,166`), `test_r5_m21` `57` bad |
| `ast.Div`, `/=`, `**=`, `2**-1`, `Fraction**2`, `2**True` | `oracle`, `emitter` | **BLOCKED** | `L1284-1301` |
| Nested `x.a.b`, dunders, `sys.modules`, `os.environ` write, `Path.stat` | `oracle`, `emitter` | **BLOCKED** | `L1390-1523` |
| `json.loads` hook tampering (`**kw`, `parse_int`, alias) | `emitter` | **BLOCKED** | `_is_allowed_json_loads_call` (`L1141-1167,1547-1551`) |
| `subprocess.run` (`shell=True`, `*args`, `executable=`, `9` args) | `emitter` | **BLOCKED** | `L1552-1567` (`AST_SHELL_EXEC`) |
| `subprocess.run(["/bin/sh", "-c", "echo hi"])`, `os.environ.get` | `emitter` | **ALLOWED (by design -> `P2-12`)** | Emitter invokes `lake`/`leanchecker`; `oracle` profile forbids both `subprocess` and `os`. |
| `S = "%f"; S % x`, `S %= 1`, `f"{x:{s}}"` | `oracle`, `emitter` | **PASSED (`P2-14`)** | Produces `str` only (`0` float object, `0` attr traversal). |
| `match (lambda s: s): case parse_exact_rational_str:` | `emitter` | **PASSED (`P2-14`)** | `MatchAs.name` is `str`, not `ast.Name(Store)` — `lambda` still AST-checked (`0` float capability). |
| `p = (Path('.'),)[0]; p.read_text()`, `type X = int` | `emitter`/`oracle` | **PASSED (`P2-14`)** | `read_text` already in `Q_EMITTER_ALLOWED_ATTR_CALLS`; `TypeAlias` gains no capability. |

**Conclusion on Study 2:** **Zero `P0` and zero `P1` defects** across Panel A (`PASS 0|0|3`), Panel B (`PASS 0|0|6`), and Host Council adversarial verification.

### Non-Blocking `P2` (`15` Total) — `pc-wsc-seq/` R5
1. **`P2-1`..`P2-13` (Carried unchanged from R4 `AUDIT_PCWSC_FINAL_DEC06.md`):** Synthetic OOD/L16 omission (`P2-1`), `L=4` `depth>=8` exclusion (`P2-2`), stale docstrings (`P2-3`), trivial cal triangle (`P2-4`), unconditioned `median_slack_within_3x` (`P2-5`), TOML parser (`P2-6`), underscore/`-0` coercion (`P2-7`), carried R1 notes (`P2-8`), `_get_default_oracle` `sys.modules` cache (`P2-9`), synthetic JSON `depth`/`num_seeds` (`P2-10`), `read_text` vs `exec_module` (`P2-11`), `subprocess.run` `argv[0]` allowlist (`P2-12`, re-flagged by Panel A/B), `STAGE1_REPORT.md:62-63` `payload_sha256` vs file SHA-256 (`P2-13`).
2. **`P2-14` (Panel A + Panel B `P2-1`/`P2-2`/`P2-4`/`P2-6` + Host):** Defense-in-depth AST/static gaps with zero `float`/secret-read capability: dynamic `f"{x:{s}}"` (`L1307-1316`), non-Constant `S = "%f"; S % x` (`L1303-1305`), `MatchAs.name`/`ExceptHandler.name` rebinding `imported_locals` (`L1321-1331`), `_is_path_expr` tuple/call blind spot (`L1092-1106`), and `sorryAx` vs `\bsorry\b` (`L757-759`, caught live by `#print axioms`).
3. **`P2-15` (Panel B `P2-5`):** `render_stage1_report` (`pcwsc_seq_verify.py:2396,2402,2411`) hardcodes `"0 uncounted metadata bits"`, `"10/10"` / `"0/30"` / `"0/20"`, and `"39/16"` instead of interpolating directly from `verdict` fields (`KG-BPW` and `KG-CERT-SYNTH` still enforce the underlying invariants).

---

## 5. Final Sign-Off Disposition

- **`EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/` R4):** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 11`)** — Close `P1-1` unguarded `json.loads` float bypass in `pcwsc_verify.py` `audit_pure_q_oracle_ast` (+ add `test_pcwsc.py` negative controls; optionally clarify `STAGE1_REPORT.md:17` `P2-10` wording).
- **`EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/` R5):** **`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 15`)** — Ready for sign-off; `0` blocking findings, `0` regressions.
- **Verified Invariants:** `0` `P0` defects across both studies, `541/541 []` Pure-`Init` Lean `4.36.0` (`7/7 leanchecker --fresh RC=0`, both emitters `byte_parity=True`), C11 `-O2` & ASan/UBSan `2/2 RC=0`, `3x -I` bit-exactness across all oracles/verifiers/tests/emitters, `aletheia audit-check PASS`, `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`, `ELF=0`.
