# Surgical Final P1 Closure Receipt: `EXP-PC-WSC-V1.1` (R4) & `EXP-PC-WSC-SEQ` (R5)

- **Worker:** `pcwsc-surgical-p1` (`#7067`, closing final `1+1` P1s from `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_FINAL_DEC06.md`, `sha256: 42525c58d3b077dec3a8a6b016fa1894db5f5a57c0ac2ea9a23f4552a164f351`)
- **Timestamp (UTC):** `2026-12-06 09:13Z`
- **Compliance:** Strict `H4` zero-Claude, `$0.00` GPU/API spend, K-06 `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300` serialization (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 MALLOC_ARENA_MAX=2`), `0` `.lean` edits, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path literals across both study directories.
- **Combined Lean `4.36.0` Status:** **`541/541` literal `[]` axioms** (`275/275` V1 + `266/266` SEQ, unchanged `.lean` SHAs, **`7/7` `leanchecker --fresh RC=0`**).

---

## 1. `EXP-PC-WSC-V1.1` (`$HOME/Projects/expedition/studies/pc-wsc-v1/`) — `P1-1` CLOSED + Cross-Repo AST Hardened

- **Producer (`pcwsc_real_model.py`, `sha256: ec86bf34c1f86d8c997386f33befa20bf50815695641c65ebf735c0f1f6b3fdf`):**
  - Wrapped Tier-2a `rho_star_layers` (`A8`, `A8_dual`) in `format_rho_star_diagnostic_record(..., executed_dense_mode=DENSE_EXECUTED_MODE, actual_quant_path=DENSE_QUANT_PATH)`.
  - Emitted explicit `executed_mode` & `actual_quant_path` on `by_bitwidth["2bit"|"3bit"]["arms"]["A8"|"A8_dual"]` and `a8_executed_dense_mode` / `a8_actual_quant_path` / `rho_star_main_arm_role` in `operator_scope`.
  - Regenerated `artifacts/tier2a_smollm2_results.json` (`sha256: 28b23b2c1ab1313f5c7c02f69e4f5d51b5aae02692d5b77dd99344c088177602`) live via K-06 `host_resource_guard.py`: **`wall=156.59s`, `peak_rss=2402.98 MiB < 2560 MiB` (`rss_within_2_5_gib_limit=True`)**, `16/16` Tier-2a layers explicitly log `executed_dense_mode=full_quant_feistel`, `actual_quant_path=had163_actgram_ef_feistel_dense`, `diagnostic_rho_star_recommendation=full_quant_feistel`, `diagnostic_matches_executed=True`.
  - `artifacts/smollm2_360m_manifest.json` (`fce5ddf7f825343d8b68b4f6b35660de5d11599ba20066988827a0ba0e440dc1`) and `artifacts/smollm2_360m_cert.lean` (`adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23`, `42/42 []`) remained **byte-for-byte identical**.
- **Strict Verifier & AST Auditor (`pcwsc_verify.py`, `sha256: 9a638d7b65be01262df729c4b67174fd582c7ea89674612f0a782188c4777966`):**
  - Removed all `.get()` fallbacks on Tier-2a `executed_dense_mode` / `diagnostic_rho_star_recommendation` / `actual_quant_path` / `diagnostic_matches_executed` / `operator_scope` / arm metadata in `_verify_rho_star_mode_consistency`; rejects ambiguous `selected_branch`, requires exact keys via strict subscript checks, fails closed with `[RHO_STAR_MODE_MISMATCH]` (live-confirmed against pre-fix `tier2a_smollm2_results.json`), and records honest `tier2a_diagnostic_matches_executed_count`.
  - Hardened `audit_pure_q_oracle_ast` with `_ORACLE_ALLOWED_ATTR_CALLS` strict exact-Q attribute-call allowlist + `format`/`format_map`/`vformat`/`get_field`/`get_value`/`Formatter`/`Template` bans + `%`-format and float-spec f-string bans.
  - Synchronized `STAGE1_VERDICT.json` (`5cf16bd6a6b44569a95ec047e622114a9fd053cc25595ff879f61d6fa9038d67`, `payload_sha256: 8cc331db86d8fadd9061c8bfa0a58d5b819a5d8d31fef9ebbec8b70b18c8bc90`, `STAGE1_PARTIAL_FRAGILE`) and `STAGE1_REPORT.md` (`aa158f528152994d348ee043b643ff35b2008a665b8ca1d8680bf0a2207709e3`).
- **Tests, Determinism, C11, Lean & Audit-Check:**
  - `test_pcwsc.py` (`2313f5af40a93a7cdd16f4bc4dcf39f9c30b459be9e95a616c2cc2eb0094ca3f`): **`10/10 x 3 = 30/30` UT** + **`27/27` domain-valid R5 mutants** (added `R5-M26` Tier-2a missing/tampered `executed_dense_mode` fail-closed controls, `R5-M27` `str.format`/`format_map`/attr-call allowlist controls, and `test_tier2a_executed_dense_mode_fail_closed_and_honest_divergence`; fixed docstring count).
  - `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr): `pcwsc_oracle.py` `037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb`; `pcwsc_verify.py --check` **`f12650f419ec218ddbbaf94453b23b2fcbdb685dc9e50f26c4bf7db0337ea657`** (`275/275 []`, `4/4 leanchecker --fresh RC=0`, `byte_parity=True`).
  - C11 (`c11/pcwsc_kernel.c`): `-O2` (`overhead=0.996302`, `checksum=4.463620`) & ASan+UBSan (`overhead=1.006559`, `checksum=4.463620`), `2/2 RC=0`, `0 B` stderr, `ELF=0`.
  - `SHA256SUMS` (`d36abb086dd822a1e915c866df046671e9d34569fcf06446dcdcda431bbff5cb`): **`26/26 OK`** (`sha256sum -c`).
  - `$HOME/.local/bin/aletheia audit-check`: **`PASS`** (`27/27` files, `8` py, `8` json, `3` lean, `0` findings/notices, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path leaks).

---

## 2. `EXP-PC-WSC-SEQ` (`$HOME/Projects/expedition/studies/pc-wsc-seq/`) — `P1-1` CLOSED

- **Strict Exact-Q AST Allowlist (`pcwsc_seq_verify.py`, `sha256: d61c7861b64400b1419ea176df755b391f649ec70f050d12b53dba73288aec93`):**
  - Tightened `audit_pure_q_ast` Pass 3 to enforce strict profile-scoped `q_allowed_attr_calls` (`Q_ORACLE_ALLOWED_ATTR_CALLS` / `Q_EMITTER_ALLOWED_ATTR_CALLS` — permitting ONLY `math.{gcd,isqrt,lcm,comb,factorial}` and explicit pure non-formatting methods needed by the oracle/emitter) on EVERY `ast.Call` over `ast.Attribute` (`[AST_BANNED_ATTR_CALL]`).
  - Added `"format"`, `"format_map"`, `"vformat"`, `"get_field"`, `"get_value"`, `"Formatter"`, `"Template"` to `Q_BANNED_ATTRS` and `"format"`, `"Formatter"`, `"Template"` to `Q_BANNED_BUILTINS`, plus banned string `%`-formatting and float format specifiers in `ast.FormattedValue` (`[AST_BANNED_FORMAT]`).
  - Synchronized `STAGE1_VERDICT.json` (`f22b8c8835fc7830007cc2cc18d14af69272ceef65962b063cad7ac0f666c0c8`, `payload_sha256: 24e26f0b445dc5310dfb4a98ce0a965ebad935a013787bbfa598a772dd6e9480`, `overall_integrity_pass=True`, `LIVE_LEAN_VERIFIED_PASS`) and `STAGE1_REPORT.md` (`e500b22205718612a7650c871be49b9f1dc60ae4057c0824eae4c253853ef119`).
- **R5 Mutants, Determinism, `--study-dir` Parity, Lean & Audit-Check:**
  - `test_pcwsc_seq.py` (`ba3a4ab0799b7e5a0c9479e461ff24046583d0c902841d77b5af21445e129e07`): **`28/28 x 3 = 84/84` PASS** (`0` warnings); expanded `test_r5_m21` from `38+3` to **`57` bad + `4` good** cases explicitly blocking `"{0.__globals__[__builtins__]}".format(fn)`, `"{0.__globals__[sys].modules[os].environ[HOME]}".format(q_div)`, `"{x.__class__.__mro__}".format_map({"x": 1})`, `str.format(...)`, `str.format_map(...)`, uncalled `.format` refs, `format(fn, "")`, `string.Formatter`, f-string `__globals__`, `%`-formatting, float f-spec, and unallowlisted method calls.
  - `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr): `pcwsc_seq_oracle.py` `c22de25486ff4cf4cef122fcfcd1ac09382a92842d4ceea29940a7a87b1a2af9`; `pcwsc_seq_cert_emitter.py` disk-exact `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`; `pcwsc_seq_verify.py --static-lean` `47d796a77a3a69cb360288fbace8eb5375bf13c6586c72ff69beae29ba4877d1`; `pcwsc_seq_verify.py --check` AND read-only `--study-dir <RO_SNAP> --check` **`9fd492bb8853469a045376f8b03915a8b5a7f3f052fa2a33c4ae3b82157f142c`** (`266/266 []`, `3/3 leanchecker --fresh RC=0`).
  - `SHA256SUMS` (`94056ba70aeebb3bbf0bb3700189758ce66cc4fce52a06cf4525b2cebb0c73fc`): **`18/18 OK`** (`sha256sum -c`).
  - `$HOME/.local/bin/aletheia audit-check`: **`PASS`** (`19/19` files, `6` py, `4` json, `3` lean, `0` findings/notices, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` host-path leaks).

---

## 3. Unchanged Lean `4.36.0` SHA-256 Anchors (`541/541 []`, `7/7 leanchecker --fresh RC=0`)

- `studies/pc-wsc-v1/lean/PCWSCCompositionCert.lean`: `d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581` (`233/233 []`)
- `studies/pc-wsc-v1/artifacts/smollm2_360m_cert.lean`: `adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23` (`42/42 []`)
- `studies/pc-wsc-seq/lean/PCWSCSeqDepthCert.lean`: `27e84e0cf0b95e76b643fae4b3f7a11a88d9212f6c7530122a581170c65302ae` (`237/237 []`)
- `studies/pc-wsc-seq/artifacts/smollm2_seq_depth_cert.lean`: `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8` (`29/29 []`)
