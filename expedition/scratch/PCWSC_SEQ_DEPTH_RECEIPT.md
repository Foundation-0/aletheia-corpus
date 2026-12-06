# Receipt: `EXP-PC-WSC-SEQ` — P0-1 A-Priori Depth-L Certificate, R1 P1-1..5 & R2 P1-1..3 Remediation

- **Study Directory:** `$HOME/Projects/expedition/studies/pc-wsc-seq/` (strictly isolated from `studies/pc-wsc-v1/`, 0 file collisions)
- **Workers:** `pcwsc-seq-p0-fix` (`#7022`, remediating `AUDIT_PCWSC_SEQ_DEC05.md` `#7021`); `pcwsc-seq-r2-p1-fix` (`#7029`, remediating `AUDIT_PCWSC_SEQ_R2_DEC06.md` `#7028`)
- **Scientific Verdict (`H5`):** **`PARTIAL/FRAGILE`** (`overall_integrity_pass = True`; Wishart-safe synthetic `N_cal=1024=16K` passes both `KG-SEQ-SYNTH` and a-priori `KG-CERT-SYNTH` on `30/30` seeds, while live `SmolLM2-360M` in the under-determined `N_cal=738 < K=2560` regime honestly exhibits `OVERFIT_OBSTRUCTION` on both PPL/KL and held-out a-priori certificate transfer)
- **Novelty Tag (`Law 4`):** `N0`
- **Compliance:** `H4` strict `0` Claude, K-06 `host_resource_guard.py` exclusive lock serialization (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, peak RSS `2306.49 MiB < 2560 MiB`, `192.972s`), `0` unbounded `grep -R`, `0` weights/ELF/pycache/`.lake`/symlinks/CRLF/bare asserts.

## 1. Audit Remediation Closure Matrix (`AUDIT_PCWSC_SEQ_DEC05.md`: `1/1 P0`, `5/5 P1` Closed)

- **`P0-1` (CLOSED — ZERO Eval Back-Fitting + R5 Negative Controls):**
  - Eliminated eval-curve back-fitting (`max(d_val - 1.05 * prev_d, 0) + eps`) completely in both `pcwsc_seq_real.py` and `pcwsc_seq_lab.py`.
  - Per-layer `(Lambda_l, eps_l)` are now derived strictly a priori (`cert_derivation_mode = "apriori_cal_only_zero_eval_access"`, `uses_eval_hidden_states = False`) from compiled weights and calibration activations ONLY (layerwise local quantization+edit residual 2-SE calibration UCB + directional absorbed propagation factor on `cal`, plus deterministic spectral-norm operator-bound telemetry), with a fixed a-priori drift budget derived strictly from the base model `S0` on `cal` (`1.0x` base final RMS: `16321/125 = 130.568` on SmolLM2-360M).
  - **Honest Non-Circular Results (ZERO Fudging):**
    - **Synthetic (`N_cal=1024=16K`, Wishart-safe):** `S3` passes true a-priori cert + budget on **`10/10` seeds at `L=4, 8, 16`** (`KG-CERT-SYNTH = True`), honestly breaks on OOD (`0/10` at all depths), while R5 negative controls reject **`S3_overfit` (`0/10` at `L=4, 8, 16` = `0/30`)** and reject **`S1` & `S4` (`0/10` at `L=8, 16` = `0/20`)** (`cert_r5_negative_control_pass = True`).
    - **Live `SmolLM2-360M` (`N_cal=738 < K=2560`, 24 layers):** Calibration triangle-inequality soundness holds `24/24` on all 4 arms; on held-out eval, removing eval back-fitting honestly exposes `OVERFIT_OBSTRUCTION`: `S3` crushes `cal` drift to `3.11` vs `eval_id = 39.84` (`12.8x` gap), breaking its a-priori bound on `16/24` layers (`8/24` ID, `8/24` OOD, honest exact-Q median slack `0.5295x`, `final_B = 140.77 > budget = 130.57`, `KG-CERT-REAL = False`); `S2` satisfies `23/24` ID / `22/24` OOD (`final_B = 15,462 > budget`, `gate = False`); AND **R5 negative controls machine-checkably reject catastrophic arms `S1`** (`final_B = 5,436.40 >> 130.57`, `eval_id = 132.93 > 130.57`) **and `S3_overfit`** (`cal_ov = 0.21 -> eval_id = 78.87` `383x` gap, `6/24` ID layers, `med_slack = 0.6149x`) (`KG-CERT-INTEGRITY = True`, `KG-CERT = False`).
- **`P1-1` (CLOSED):** Added `parse_constant` rejecting `NaN`/`Infinity`/`-Infinity`, strict `_parse_float_strict` rejecting overflow (`1e999`), underflow (`1e-999`), and `-0.0` via `math.copysign`, bounded exponents (`[-200, 200]`) in `parse_exact_rational_str`, `object_pairs_hook=reject_duplicate_keys`, and `allow_nan=False` across both `pcwsc_seq_verify.py` and `pcwsc_seq_cert_emitter.py`.
- **`P1-2` (CLOSED):** Removed `import shutil` from `pcwsc_seq_cert_emitter.py` (safe `PATH`/`os.access` lookup) and enabled full `audit_pure_q_ast(..., profile="emitter")` on `pcwsc_seq_cert_emitter.py` inside `build_verdict` (`cert_emitter_pure_q_ast_ok = True`, gating `KG-HYGIENE`).
- **`P1-3` (CLOSED):** Hardened `audit_pure_q_ast` with full `ast.walk(tree)`, strict module allowlists (`oracle` bans `os`/`pathlib`/`subprocess`/`tempfile`/`shutil`; `emitter` bans `shutil`), `ast.Pow` negative/non-int/non-const/Fraction bypass ban (`2 ** -1`, `2 ** x`, `a **= b`), `pow`/`open`/`input`/`exit`/`quit` builtin bans, full dunder escape ban (`__class__`, `__dict__`, `__mro__`, `__base__`, `__bases__`, `sys.modules`, etc.), `math.{gcd,isqrt,lcm,comb,factorial}`-only allowlist, and recursive block `AST_DUP_DEF`.
- **`P1-4` (CLOSED):** Replaced `clean_lean_source` with a character-by-character Lean 4 lexer handling nested `/- ... -/`, `-- ...`, raw strings `r"..."`/`r#"..."#`, interpolated strings (`ident!"{...}"`, `ident! "{...}"`, `dbg_trace "{...}"`) via `interp_stack` so `{sorry}` stays visible, char literals `'\''`, and Unicode `Cf` rejection; added `partial`, `constant`, `mutual`, `open`, `local`, `scoped`, `@[` attribute, and `; theorem` bans plus `theorem`/`lemma` signature extraction.
- **`P1-5` (CLOSED):** Replaced count-only `>= 100` check with exact 237-theorem name manifest + 24-theorem normalized signature checklist on `PCWSCSeqDepthCert.lean` and exact 29-theorem manifest & signature checklist on `artifacts/smollm2_seq_depth_cert.lean`; default `--write`/`--check` runs live `lake build` + `#print axioms` + `leanchecker --fresh`, while `--static-lean` emits `lean_overall_status = "UNVERIFIED_STATIC_ONLY"`, `KG-LEAN-LIVE = False`, `overall_integrity_pass = False`, and refuses `--write`.
- **Bonus `P2` Cleanups:** Fixed `P2-1` explicit `Q0 : Nat` in `PCWSCSeqDepthCert.lean:980`, `P2-2` `DEFAULT_NUM_LAYERS = 24` in `pcwsc_seq_real.py`, `P2-6` exact synthetic ratio parity, `P2-7` exact `1/1024 = 0.0009765625` p-values, `P2-8` synthetic `target_steering_cos` table column, and `P2-9` bounded exponents in `parse_exact_rational_str`.

## 1b. R2 Verifier & AST Hardening Closure (`AUDIT_PCWSC_SEQ_R2_DEC06.md`: `3/3 P1` Closed, `0` GPU / `0` `.lean` Edits)

- **`R2 P1-1` (CLOSED — Exact 14-Array & Scalar Lean-Cert-to-JSON Parity):** Added `verify_cert_json_parity` inside `pcwsc_seq_verify.py` (enforced inside `_build_verdict_with_modules` / `build_verdict`): parses all `14` concrete Lean arrays (`s1/s2/s3/s3Overfit` `LayerParams`, `CalRmsScaled`, `EmpiricalRmsScaled`, `s2/s3 EmpiricalOodRmsScaled`) and `26` scalar/computed defs from `clean_lean_source(smollm2_seq_depth_cert.lean)`, rejects duplicate `def`s and malformed tokens (`[CERT_JSON_PARITY_MISMATCH]`), independently cross-checks `s3MedianSlackNum/Den` & `s2MedianSlackNum/Den` against exact integer-ceiling bounds, and verifies full deterministic byte parity against `emit_smollm2_lean_cert` run in an isolated temp dir (`[CERT_EMIT_PARITY_MISMATCH]`).
- **`R2 P1-2` (CLOSED — `--study-dir` Split-Brain Eliminated):** Removed top-level static `from pcwsc_seq_oracle import ...` in `pcwsc_seq_verify.py`; `_load_audited_study_modules` now rejects symlinks/path-escapes, runs `audit_pure_q_ast` on `study_dir/pcwsc_seq_oracle.py` and `study_dir/pcwsc_seq_cert_emitter.py` BEFORE loading, dynamically imports both via `importlib.util.spec_from_file_location` without writing bytecode or leaking `sys.modules`/`sys.path`, verifies `__file__`/SHA-256/`q_verify_depth_certificate` binding parity, executes ONLY `study_dir`'s audited oracle (`run_exact_q_oracle_suite` gated fail-closed by `[ORACLE_SUITE_FAIL]`, `q_verify_depth_certificate`, `canonical_json_bytes`, `reject_duplicate_keys`) and emitter (`load_strict_exact_json`, `emit_smollm2_lean_cert`), and passes live `--check` on a read-only `--study-dir` snapshot from `/tmp`.
- **`R2 P1-3` (CLOSED — AST `ImportFrom`/Alias/Chained-Attr/`sys.path` Hardening):** Hardened `audit_pure_q_ast` with strict two-pass `Import`/`ImportFrom` per-module/per-profile member allowlists (`Q_ORACLE_ALLOWED_FROM`, `Q_EMITTER_ALLOWED_FROM`, `Q_ORACLE_ALLOWED_ATTRS`, `Q_EMITTER_ALLOWED_ATTRS`), full alias resolution via `_resolve_dotted_ref` across chained `ast.Attribute` nodes, module/symbol shadowing & bare module/restricted-object re-aliasing bans (`AST_ALIAS_SHADOW`, `AST_MODULE_ALIAS`), `json.loads` non-float `parse_float`/`parse_constant` enforcement in `emitter` (`AST_FLOAT_JSON_LOADS`) and full ban in `oracle` (`AST_BAD_FROM_IMPORT`/`AST_BANNED_ATTR`), `subprocess.run(..., shell=...)` ban (`AST_SHELL_EXEC`), `os.environ` mutation ban (`AST_ENV_MUTATION`), and `sys.path` restriction to `Compare` + exact `_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))` `sys.path.insert(0, _SCRIPT_DIR)` (`AST_SYS_PATH_MUTATION`).

## 2. Pure-`Init` Lean `4.36.0` Verification (`266/266` Literal `[]` Axioms, `3/3` `leanchecker --fresh RC=0`)

- **Core Library (`lean/PCWSCSeqDepthCert.lean` + `lean/VerifyAxioms.lean`):**
  - `237/237` exact manifested public theorems (`24/24` core signatures pinned, `0` warnings, `"packages": []`).
  - Live `#print axioms`: `237/237` literal `[]` (exact match to `lean/axioms.log`); `leanchecker --fresh`: `PCWSCSeqDepthCert RC=0`, `VerifyAxioms RC=0`.
- **Standalone Real-Model Concrete A-Priori Depth-24 Certificate (`artifacts/smollm2_seq_depth_cert.lean`):**
  - `29/29` public theorems (`29/29` literal `[]` axioms, exact match to `artifacts/smollm2_seq_depth_cert.axioms.log`, `0` warnings, `lake build RC=0`, `leanchecker --fresh RC=0`).
  - Machine-checks `cal` triangle soundness (`24/24` for `S2` & `S3`), bit parity (`244,500,480`), honest held-out ID & OOD overfit certificate breaks (`smollm2_s3_eval_id_breaks_apriori_cert`, `smollm2_s2_eval_id_breaks_apriori_cert`, `smollm2_s3_ood_breaks_apriori_cert`, `smollm2_s3_apriori_bound_exceeds_budget`), AND explicit R5 negative certificate controls (`smollm2_r5_neg_ctrl_s1_rejected_bound_exceeds_budget`, `smollm2_r5_neg_ctrl_s3_overfit_rejected_breaks_apriori_cert`).

## 3. `3x -I` Bit-Exact Determinism, Unit/R5 Mutants & `aletheia audit-check`

- **`3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr):**
  - `pcwsc_seq_oracle.py`: `c22de25486ff4cf4cef122fcfcd1ac09382a92842d4ceea29940a7a87b1a2af9`
  - `pcwsc_seq_cert_emitter.py`: emitted `.lean` == disk `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`
  - `pcwsc_seq_verify.py --static-lean`: `47d796a77a3a69cb360288fbace8eb5375bf13c6586c72ff69beae29ba4877d1` (`KG-LEAN-LIVE=False`, `UNVERIFIED_STATIC_ONLY`)
  - `pcwsc_seq_verify.py --write --check` (live Lean 4.36.0): `8098c8ecf469d7c01fdc3ec10ebecec58d3d11dd2ee86ac09607a4ae28efbecf`, `RC=0`, `0 B` stderr, `payload_sha256: 7dbb84f5adaa2960cb1ffb05e0d8c47207efab2cf1038b39f75bb37c221747c9`
  - `test_pcwsc_seq.py`: `27/27 x 3 = 81/81` PASS (`7` core + `20` domain-valid R5 planted-fault mutants covering P0-1, R1 P1-1..5, and R2 P1-1..3, `0` warnings).
- **`aletheia audit-check`:** `PASS` on `$HOME/Projects/expedition/studies/pc-wsc-seq` (`18/18` files, `6` `.py`, `4` `.json`, `3` `.lean`, `--lean-audit --allow-project-import PCWSCSeqDepthCert --safety-scan --include-host-hygiene --strict-ancestors`, `0` findings/notices, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `LEAK=0`).

## 4. Complete 18-File SHA-256 Manifest (`studies/pc-wsc-seq/`)

- `STAGE1_VERDICT.json`: `1a0e314f0dc03a9b13f5229639bf58449715c169d82909194d88dab6676a53f6` (`payload_sha256`: `7dbb84f5adaa2960cb1ffb05e0d8c47207efab2cf1038b39f75bb37c221747c9`)
- `STAGE1_REPORT.md`: `6d33c25cb2225905852c3d8695ef7613bf6d61ab886adfae02188927a9f76b82`
- `lean/PCWSCSeqDepthCert.lean`: `27e84e0cf0b95e76b643fae4b3f7a11a88d9212f6c7530122a581170c65302ae`
- `lean/VerifyAxioms.lean`: `dbb29fe6a76ecb3123385b225b1d377a27876f50fc80d24f0843778eb9ee8b78`
- `lean/axioms.log`: `eeb6608429f4a02ba9b8742dcd9abc5e7dc1b89a2042aa01feb31c5e75216077`
- `lean/lakefile.toml`: `10a6f17b9f2c715a224334f06cdeab5a0a8ee9deadf693b9c314ddc169eead38`
- `lean/lake-manifest.json`: `d169a8107999f02da53c5c6b5f770db9353775a63def9df61bd393c4cbf37937`
- `lean/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `artifacts/smollm2_seq_depth_cert.lean`: `01ae56256e5a05b7d2ebb3087c7a4be1a4f509da5ebc9577aac4cb11bc3956b8`
- `artifacts/smollm2_seq_depth_cert.axioms.log`: `589a8cc1d0fc13fd991165b99a1d243c31cdb0228a6dd966932a6f51b24eabe7`
- `artifacts/pcwsc_seq_synthetic_results.json`: `b236a8aac925a4e2102f7268ffa99243c7be329202f208b1481bae093f5d271e` (`payload_sha256`: `6ece51400352e96cad38cf6b8d021ff6375b2ed090e8950e910d3e9176f32d7d`)
- `artifacts/pcwsc_seq_real_results.json`: `2f200a76939978a9d9911a49071c80b88a6a05bc17c0622d0aa3bf7b6d550a28` (`payload_sha256`: `c312b8d0afde58eff1f24a3300d0c4ba7565b39f9a44f345e74bef848161c663`)
- `pcwsc_seq_oracle.py`: `be663bcff37e46350a8f940bbe8b603c1fd6aa328fade25adf03dec239d6d51c`
- `pcwsc_seq_cert_emitter.py`: `d07017dde68aff222202b60fbb38373cf557020d9a86879789f3f44a84d0f55f`
- `pcwsc_seq_lab.py`: `2f4b5a94ee3aa8267df7545c98de2020962b2be92adf0b8d960312e6078cba5e`
- `pcwsc_seq_real.py`: `db762e32ec8248652f2c222d592d70885d44a5d241c9d6c96db12bd13edd6c0a`
- `pcwsc_seq_verify.py`: `b4010fb00284023379cace05d10e95d08e2b147cd1a8e40e126ee10c3c86e2f7`
- `test_pcwsc_seq.py`: `bf238662386a6b0d4e2591f7c48b26a94f54df9651a0bd1a1190d5db14b7d58`
