# Blinded 2-Arch H4 External Critiques — `EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`)

- **Audit ID:** `AUDIT-PCWSC-SEQ-DEC05`
- **Date (UTC):** `2026-12-06T06:08Z`
- **Auditor:** `council-pcwsc-seq` (`#7020`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude)
- **Snapshot Isolation:** One RO snapshot (`chmod -R a-w`, `18` study files) staged during panel execution and deleted post-verdict (`SNAP_GONE=1`).
- **Prompt SHA-256:** Panel A `58b2678c038a49b0...`, Panel B `a5cf9d2686f0e2ba...` (strictly blind: `0` LLM vendor/model/tier/CLI names).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`
- **Telemetry:** `rc=0`, `89.3s`, `10` assistant turns, `34/34` `file_system.read_file` effects (`0` failed/denied), `463,786 B` raw log (`sha256:e067b0ee83e9b7f877605dd34e1e608a1fc62769559ccfa01dfee04f66e8026f`), `homing=CONVERGING p_fail=0.15 score=+0.70`

```markdown
Audit complete. All manifest files and slices read.

```
VERDICT: BLINDED_PASS
P0: 0 | P1: 0 | P2: 2
```

## COVERAGE
- `STAGE1_REPORT.md` L1-58; `STAGE1_VERDICT.json` L1-225
- `lean/lean-toolchain` L1; `lean/lakefile.toml` L1-9; `lean/lake-manifest.json` L1-6 (`packages: []`)
- `lean/VerifyAxioms.lean` L1-239 (237 `#print axioms`); `lean/axioms.log` L1-237 (all "does not depend on any axioms")
- `lean/PCWSCSeqDepthCert.lean` L1-400, L401-800, L801-1200, L1201-1550, L1551-1834 (full 1834)
- `artifacts/smollm2_seq_depth_cert.lean` L1-189 (20 theorems); `artifacts/smollm2_seq_depth_cert.axioms.log` L1-20 (all clean)
- `pcwsc_seq_oracle.py` L1-320, L321-619; `pcwsc_seq_cert_emitter.py` L1-300, L301-579
- `pcwsc_seq_lab.py` L1-400, L401-795; `pcwsc_seq_real.py` L1-350, L351-700, L701-1031
- `pcwsc_seq_verify.py` L1-310, L311-620, L621-906; `test_pcwsc_seq.py` L1-415
- `artifacts/pcwsc_seq_real_results.json` L1-400, L401-803; `artifacts/pcwsc_seq_synthetic_results.json` L1-120, L5650-5695

## FINDINGS
- **P0**: none.
- **P1**: none.
- **P2**:
  1. `lean/PCWSCSeqDepthCert.lean:979-981` — `telescopicSum_append_step` references undeclared `Q0`, relying on Lean's `autoImplicit` auto-binding. The statement remains true for all `Q0` (pure associativity, proved by `rw [Nat.add_assoc]`), so no soundness impact, but it is a clarity/style gap in an otherwise explicit file.
  2. `pcwsc_seq_real.py:9-10,66,640` — module docstring and `DEFAULT_NUM_LAYERS = 30` say "30 contiguous layers", while the actual study compiled 24 of 32 (`artifacts/pcwsc_seq_real_results.json` config `num_compiled_layers: 24`, `total_model_layers: 32`; `STAGE1_VERDICT.json` agrees). Stale docstring only; the executed configuration is consistent everywhere else.

## SCIENTIFIC_AND_PARITY_CHECK
- **Bit budgets**: Real S2 == S3 == `244500480` bits (`artifacts/pcwsc_seq_real_results.json` arms S2/S3 `total_bits`; `STAGE1_VERDICT.json` `smollm2_real.s2_total_bits/s3_total_bits`), S1 = `244039680` ≤ S2. Independently re-derived from `artifacts/smollm2_seq_depth_cert.lean:101-104`: `24 × (960×(16+6×479+16) + 960×(16+6×1279+16))` = 24 × (2,789,760 + 7,397,760) = 244,500,480, with bpw `1453/480` (o_proj) and `3853/1280` (down_proj) matching. Synthetic: `39/16` bpw, per-arm totals 79,872 / 159,744 / 319,488 = depth × 19,968 for L4/8/16, S2==S3==S4 enforced by `require` at `pcwsc_seq_lab.py` (BPW_PARITY_FAIL gate).
- **Sequential honesty**: `pcwsc_seq_real.py` S3 loop propagates `h_seq` through the previously compiled quantized `qo_bf16`/`qd_bf16` weights (no S0 teacher-forcing); disjoint cal (738 tok) / ID (407) / OOD (485) / target splits confirmed in config; `S3_overfit` uses `cal_overfit_tokens: 64` vs regularized 738 < K=2560.
- **H5 honesty**: `PARTIAL/FRAGILE` with `KG-SEQ-REAL-ID=false`, `KG-SEQ-REAL-OOD-NO-OVERFIT=false`, and explicit `OVERFIT_OBSTRUCTION` disclosure — identical across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and result JSONs (S3 ID PPL 88.38164 > S2 87.40148; OOD PPL 39.68856 > 25.255181).
- **Exact-Q vs Lean slack parity**: Python exact-Q median slack `236339036921384043176248081/155283864266752000000000000` (real results S3 cert) vs Lean integer-ceiling `115401289839/75822199349` (`smollm2_seq_depth_cert.lean:122-123`), both ≈1.522x ≤ 3x and explicitly distinguished in `STAGE1_REPORT.md` §4. Cert layer params/empirical vectors match the results JSON verbatim; 24/24 telescopic satisfaction; all 237 library + 20 cert theorems show literal no-axiom dependence.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--oneshot -Q --max-turns 48 --run-budget 720`)

- **Command:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`
- **Telemetry:** `rc=0`, `363.9s`, `17,736 B` output (`sha256:eb7c727d1a5a6c70ed12cbaefc0a7c41b45ad6826eda8489b5a7f6d56894bcfc`), `homing=ORBITING p_fail=0.22 score=+0.55`

```markdown
VERDICT: HOLD
P0: 1 | P1: 8 | P2: 10

COVERAGE
Read via parallel `read_file` slices:
- STAGE1_REPORT.md: 1-58
- STAGE1_VERDICT.json: 1-225
- lean/lean-toolchain: 1
- lean/lakefile.toml: 1-9
- lean/lake-manifest.json: 1-6
- lean/VerifyAxioms.lean: 1-239
- lean/axioms.log: 1-237
- lean/PCWSCSeqDepthCert.lean: 1-400, 401-800, 801-1200, 1201-1550, 1551-1834
- artifacts/smollm2_seq_depth_cert.lean: 1-189
- artifacts/smollm2_seq_depth_cert.axioms.log: 1-20
- pcwsc_seq_oracle.py: 1-320, 321-619
- pcwsc_seq_cert_emitter.py: 1-300, 301-579
- pcwsc_seq_lab.py: 1-400, 401-795
- pcwsc_seq_real.py: 1-350, 351-700, 701-1031
- pcwsc_seq_verify.py: 1-310, 311-620, 621-906
- test_pcwsc_seq.py: 1-415
- artifacts/pcwsc_seq_real_results.json: 1-400, 401-803
- artifacts/pcwsc_seq_synthetic_results.json: 1-120, 2555-2624, 3907-3976, 5630-5695 (summary/config plus L4/L8/L16 headers; intermediate seed rows not exhaustively read, per manifest guidance)

Enumeration note: one read-only `ls -la` was used to confirm the 18-file manifest; it made no changes. No Python, Lean, hash, or test command was executed. Hashes are compared as claimed strings, not recomputed.

FINDINGS

P0
P0-1. The depth certificate is a data-fitted tautology presented as independent verification.
- Mechanism: in the real pipeline, `prev_d` is initialized to 0 and each layer’s epsilon is chosen as the observed drift residual:
  `eps_raw = max(d_val - 1.05 * prev_d, 0.0) + 0.0005` at `pcwsc_seq_real.py:715-721`; the synthetic lab uses the same construction with `+ 1e-4` at `pcwsc_seq_lab.py:594-605`.
- The emitter then recomputes bounds with `cur = (l_i*cur + s - 1)//s + e_i` and asserts `Fraction(emp_s[idx],s) <= b_q` at `pcwsc_seq_cert_emitter.py:106-127`.
- Consequently, if `B_{i-1} >= d_{i-1}`, then `B_i >= 1.05*d_{i-1} + eps_i >= d_i` (or `> d_i` via the floor); `AllLe` is guaranteed for any nonnegative empirical curve. The Lean theorem is true but vacuous as a test: `s3ComputedBounds` and `s3EmpiricalRmsScaled` at `artifacts/smollm2_seq_depth_cert.lean:131-133`, proved by `allLeBool_sound ... rfl` at `artifacts/smollm2_seq_depth_cert.lean:154-155`.
- The report presents this as `KG-CERT` “100% layer telescopic satisfaction (`24/24` layers)” at `STAGE1_REPORT.md:18`, and the verdict marks `KG-CERT: true` at `STAGE1_VERDICT.json:44` with `cert_median_slack_within_3x: true` at `STAGE1_VERDICT.json:93`, without disclosing that the per-layer slack is inserted from the same observed curve.
- This is a silent verification bypass: the certificate cannot falsify the method; it restates the data. Critical scientific-verification defect → P0.

P1
P1-1. `KG-BPW` / `S2 == S3` is structural, not an experimental parity result.
- `exact_effective_bpw` depends only on `(m,k,t_bits,scale_bits,init_bits,mask,side)`: `row_bits = ib + tb*steps + sb`, `total_bits = m*row_bits + mb + sc` at `pcwsc_seq_oracle.py:414-435`. It has no data-dependent term.
- Both arms call it with identical shapes and `t_bits`: `pcwsc_seq_real.py:291-294`; the equality check is then `require(s2_total_bits == s3_total_bits)` at `pcwsc_seq_real.py:860-861`. Synthetic does the same for S2/S3/S4 at `pcwsc_seq_lab.py:218-221` and `pcwsc_seq_lab.py:564-565`.
- No serialized bitstream is produced. The compiler uses float32 `opt_alpha` at `pcwsc_seq_real.py:355-356` and then stores/evaluates bf16 weights at `pcwsc_seq_real.py:765-766`, `830-833`, `848-851`; the report’s “0 uncounted metadata bits” at `STAGE1_REPORT.md:13` is therefore not established, and the `3.01 bpw` figure is a nominal rate, not the size of the evaluated artifact.
- The arithmetic itself is correct: o_proj `960*(16+6*479+16)=2,789,760`, down_proj `960*(16+6*1279+16)=7,397,760`, per layer `10,187,520`, times 24 = `244,500,480`; S1 = `244,039,680`. But the gate is tautological.

P1-2. Strict JSON loaders accept `NaN`/`Infinity` and do not reject exact-exponent overflow.
- `pcwsc_seq_cert_emitter.py:55-59` uses `json.loads(..., object_pairs_hook=..., parse_float=...)` but never sets `parse_constant`; Python’s default parses `NaN`, `Infinity`, and `-Infinity` into floats, violating the “without creating a single Python float” claim.
- `pcwsc_seq_verify.py:123-127` has the same omission; `_parse_float_strict` only handles `parse_float` tokens, not constants.
- `pcwsc_seq_oracle.py:87-96` parses `1e999` via `Fraction(s)` as an exact huge rational, so the emitter loader does not reject exponent overflow either.
- Tests cover only `1e999`/`1e-999` in the verifier at `test_pcwsc_seq.py:301-316`; there is no `NaN`/`Infinity` or emitter-loader test.

P1-3. The emitter is not AST-audited despite the verifier claiming it is.
- `pcwsc_seq_verify.py:8` claims “Full AST pure-Q audit on exact-Q oracle & cert emitter”, but `build_verdict` audits only `pcwsc_seq_oracle.py` at `pcwsc_seq_verify.py:498-500`, and `KG-HYGIENE` uses only `q_ast_oracle` at `pcwsc_seq_verify.py:649`.
- `pcwsc_seq_cert_emitter.py:22-25` imports `shutil`, which is itself in `Q_BANNED_MODULES` at `pcwsc_seq_verify.py:91-95`; if `audit_pure_q_ast` were applied to the emitter it would raise `AST_BAD_IMPORT`.
- The only emitter check is the manual loop at `test_pcwsc_seq.py:187-196`, which checks float constants, `ast.Div`, and bare asserts—not imports, banned names/attributes, or `**`.

P1-4. `audit_pure_q_ast` has multiple allowlist/denylist bypasses.
- At `pcwsc_seq_verify.py:383-404`, `ast.Pow` is never banned, `ast.AugAssign` is never banned, and the attribute denylist only covers six dunders. `Fraction(1,2) ** Fraction(1,2)` returns a float without any float literal or `ast.Div`; `x **= Fraction(1,2)` likewise escapes. `__class__`, `__dict__`, and `__getattribute__` are not banned.
- `Q_BANNED_MODULES` at `pcwsc_seq_verify.py:91-95` omits `os`, `sys`, `subprocess`, `tempfile`, `pathlib`, `json`, and `open`; a “pure-Q” module can still perform file I/O or spawn processes.
- `Q_BANNED_BUILTINS` at `pcwsc_seq_verify.py:86-90` does not ban `open`, `input`, or `exit`.

P1-5. The Lean lexer/scanner can hide banned constructs.
- `clean_lean_source` at `pcwsc_seq_verify.py:197-220` treats a quote as a plain string and skips to the next unescaped `"`. It does not parse Lean interpolation (`s!"..."`, `m!"..."`) or raw strings, so text inside `{...}` is erased; a `sorry` inside `s!"{sorry}"` is invisible to the static scan.
- `BANNED_LEAN_DIRECTIVES` at `pcwsc_seq_verify.py:56-83` omits `constant`, which is Lean 4’s axiom synonym; a `constant foo : False` declaration would pass the static gate (live `#print axioms` would catch a theorem depending on it, but static-only mode would not).
- The theorem extractor at `pcwsc_seq_verify.py:246` uses `^\s*theorem`; it misses `@[attr] theorem ...` on the same line, and `lemma` declarations are not counted at all.

P1-6. Lean gates are count-only, not manifest-based.
- `MIN_LEAN_THEOREMS = 100` at `pcwsc_seq_verify.py:49`; `kg_lean_static_pass` only requires `public_theorem_count >= 100`, `cert_static count >= 12`, and `packages_count == 0` at `pcwsc_seq_verify.py:621-624`.
- `test_pcwsc_seq.py:384-390` builds a temp study with 105 trivial `theorem t_i (a : Nat) : a + 0 = a := Nat.add_zero a` declarations and calls `build_verdict(..., run_live_lean=False)`; that study passes `KG-LEAN-STATIC`. There is no required-name manifest for `scaled_depth_rec`, `gramErr_identity`, `obstruction_*`, or the 20 concrete cert theorems.
- This is a concrete verifier bypass even though the delivered library happens to contain the real theorems.

P1-7. The `S3_overfit` probe is confounded; it is not a clean small-`N_cal` test.
- Real S3 uses `ridge_frac=0.25/0.35`, `alpha_abs=0.80/0.75`, `r` coefficients `0.50`, and default `damp_frac=0.05` at `pcwsc_seq_real.py:826-848`. `S3_overfit` changes to `ridge_frac=1e-4`, `alpha_abs=1.0`, `r` coefficients `1.0`, and `damp_frac=1e-3` at `pcwsc_seq_real.py:883-896`.
- Synthetic S3 uses `mu_u=0.05*trace/D`, `mu_z=0.08*trace/D`, `r2` coefficient `0.65`, and default damp at `pcwsc_seq_lab.py:494-509`; `S3_overfit` changes to `1e-5` ridge, `r2` coefficient `1.0`, and `damp_frac=1e-4` at `pcwsc_seq_lab.py:519-532`.
- Also, `cal_ov_ids` is `CAL_TEXTS[:2]` at `pcwsc_seq_real.py:652`, a subset of the 24 `CAL_TEXTS` used by regularized S3, not a disjoint calibration set across arms.
- The observed `S3_overfit` collapse (ID PPL `8449.26`, OOD `13054.37`) cannot be attributed to `N_cal` alone.

P1-8. The “absorption” Lean theorems assume the conclusion; the exact-Q “proofs” are constructed witnesses.
- `stale_leak_exact` assumes `h : vdot e x = 0` and concludes linearity on `x+delta` at `lean/PCWSCSeqDepthCert.lean:1123-1125`.
- `gramErr_identity` assumes the exact least-squares orthogonality `hnorm : vdot (vsub y (vscale opt x)) x = 0` at `lean/PCWSCSeqDepthCert.lean:1139-1141`.
- `spanOp_vadd_ignore_perp` assumes `OrthToBlocks blocks perp` at `lean/PCWSCSeqDepthCert.lean:1474-1476`.
- `absorption_resid_norm_zero` assumes `h : ∀ i, A x i = r i` and then proves the literal substitution `(W x + A x) - (W x + r) = 0` at `lean/PCWSCSeqDepthCert.lean:1497-1504`.
- The verdict’s `exact_zero_absorption: true` and `overfit_wall_proved: true` at `STAGE1_VERDICT.json:4-5` come from the oracle’s constructed `r_def` and anti-correlated `r_mismatch` (`pcwsc_seq_oracle.py:489-529`), not from real-model evidence. The theorems are valid but conditional; they do not establish that the compiler attains exact orthogonality/absorption.

P2
P2-1. `telescopicSum_append_step` uses an unbound `Q0` in its statement: `lean/PCWSCSeqDepthCert.lean:980-982`. It relies on Lean’s default `autoImplicit`; no `set_option autoImplicit` is present. `axioms.log:139` still reports no axioms. Fragile proof hygiene, and an auto-bound variable can mask a typo.

P2-2. `smollm2_s2_s3_exact_bit_parity` is `rfl` between two definitions that are literally the same expression (`s2ComputedBits` and `s3ComputedBits` at `artifacts/smollm2_seq_depth_cert.lean:112-113`, theorem at line 149). It is true but tautological, not a measurement of two encoders.

P2-3. The report’s “literal `[]` axioms” wording is inaccurate: `STAGE1_REPORT.md:20` says `20/20 concrete cert literal [] axioms`, but the logs say `'...' does not depend on any axioms` (`lean/axioms.log:1`, `artifacts/smollm2_seq_depth_cert.axioms.log:1`) and the verifier checks that exact sentence at `pcwsc_seq_verify.py:301`.

P2-4. Small synthetic-ratio inconsistencies between result JSON and verdict/report:
- L4 JSON `1.486292` at `artifacts/pcwsc_seq_synthetic_results.json:2606` vs verdict `1.486285` at `STAGE1_VERDICT.json:183`; L8 `1.722798` at line 3958 vs `1.722801` at `STAGE1_VERDICT.json:208`; L16 `1.907172` at line 54 vs `1.90717` at `STAGE1_VERDICT.json:158`.
- OOD/orth/S4 ratios differ at the 1e-6 level the same way (JSON L4 `1.10584/1.07925/3.012047` at lines 2607-2612 vs verdict `1.105842/1.079249/3.012042` at lines 184-185,192). The verdict recomputes ratios from 6-decimal means; the JSON uses full precision. Displayed 4-decimal report values are unaffected, but exact cross-file parity is not exact.

P2-5. `exact_paired_sign_flip_pvalue` is not exact arithmetic: it accumulates Python floats with a `1e-15` tolerance at `pcwsc_seq_lab.py:419-432`, and the result is rounded to 6 decimals via `_clean_float(p_id, 6)` at `pcwsc_seq_lab.py:699`. The report’s “Exact `p`” column shows `0.000977` (`STAGE1_REPORT.md:29-31`) rather than the exact `1/1024 = 0.0009765625`.

P2-6. `pcwsc_seq_real.py` documents 30 layers in the module docstring and constant (`pcwsc_seq_real.py:10,16,70`), while the delivered run/config is 24 layers (`artifacts/pcwsc_seq_real_results.json:783`). This is a stale docstring/default, not a metric error.

P2-7. The synthetic report table at `STAGE1_REPORT.md:27-31` omits target-steering cosine, although the JSON shows S3 below S2 at L8 (`0.11455` vs `0.132022`, `artifacts/pcwsc_seq_synthetic_results.json:3949-3953`) and L16 (`0.111473` vs `0.121282`, lines 45-49); S3 is only better at L4 (`0.120602` vs `0.115731`, lines 2597-2601). The real report does show the target-cos regression (`STAGE1_REPORT.md:38-44`), but the synthetic omission hides a secondary regression.

P2-8. The “live Lean” claim is self-reported: `STAGE1_VERDICT.json:55-73` stores `lake_build_rc=0`, `compiler_warnings=0`, and `leanchecker_fresh_*_rc=0`, but the snapshot contains only `#print axioms` outputs (`lean/axioms.log`, `artifacts/smollm2_seq_depth_cert.axioms.log`), not raw `lake build` or `leanchecker` transcripts. The counts are consistent, but the build/check evidence is not independently reproducible from the snapshot alone.

P2-9. S4 “matched-null” fairness is incomplete: only `dw1_r`/`dw2_r` norms are matched to S3’s recorded `s3_dw1_norms`/`s3_dw2_norms` at `pcwsc_seq_lab.py:545-547,553-555`; the nullspace edit `e_rand` at line 557 is not norm-matched to S3’s `e_t`, so the null arm’s edit strength can differ.

P2-10. `load_strict_exact_json` accepts arbitrarily large exact exponents as `Fraction` (`pcwsc_seq_oracle.py:87-96`), e.g. `1e999999`; `_scaled_metric` then multiplies the numerator by `10^6` (`pcwsc_seq_cert_emitter.py:77-83`). No overflow/DoS bound exists on this path, unlike the verifier’s `_parse_float_strict`.

SCIENTIFIC_AND_PARITY_CHECK

Bit budgets.
- Synthetic: `effective_bpw = 39/16 = 2.4375`; per-arm bits `depth * 2 * 64 * (16 + 4*(64/2-1) + 16) = depth * 19,968`: L4 `79,872`, L8 `159,744`, L16 `319,488` (`artifacts/pcwsc_seq_synthetic_results.json:193,218,168`; `STAGE1_VERDICT.json:193,218,168`). The arithmetic is correct.
- Real: o_proj `960*(16+6*(960/2-1)+16)=2,789,760`; down_proj `960*(16+6*(2560/2-1)+16)=7,397,760`; 24 layers = `244,500,480`; S1 = `244,039,680` (`artifacts/pcwsc_seq_real_results.json:373,559`; `artifacts/smollm2_seq_depth_cert.lean:109-113`; `STAGE1_REPORT.md:13,35`). `S2 == S3 == 244500480` is arithmetically exact.
- Caveat: the parity is structural, not measured (P1-1); the evaluated weights are bf16, and no serialized bitstream/side-bit audit exists, so “0 uncounted metadata bits” is not demonstrated.

H5 and OVERFIT_OBSTRUCTION.
- `H5 = PARTIAL/FRAGILE` (`STAGE1_REPORT.md:4`; `STAGE1_VERDICT.json:29`), with `KG-SEQ-REAL-ID = false` (`STAGE1_VERDICT.json:49`; `STAGE1_REPORT.md:15`) and `KG-SEQ-REAL-OOD-NO-OVERFIT = false` (`STAGE1_VERDICT.json:50`; `STAGE1_REPORT.md:16`). This is honest: S3 ID PPL `88.38164 > 87.40148` and OOD PPL `39.68856 > 25.255181` (`STAGE1_VERDICT.json:118-131`), despite S3 ID drift `0.316805 < 0.318666` (0.6% better).
- The `OVERFIT_OBSTRUCTION` disclosure is explicit: synthetic regularized OOD overfit `false`, real regularized ID/OOD PPL overfit `true`, small-`N_cal` probe `true/true` (`STAGE1_VERDICT.json:80-86`; `STAGE1_REPORT.md:46-51`). The real `S3_overfit` probe is indeed much worse (`8449.257325` ID, `13054.368673` OOD; `STAGE1_REPORT.md:44`), though the probe is confounded (P1-7).

Exact-Q vs Lean slack.
- Python exact-Q S3 median: `236339036921384043176248081/155283864266752000000000000` (`artifacts/pcwsc_seq_real_results.json:553`; `STAGE1_VERDICT.json:94`; `STAGE1_REPORT.md:18`), ≈1.5219.
- Lean integer-ceiling S3 median: `115401289839/75822199349` (`artifacts/smollm2_seq_depth_cert.lean:126-127`; `STAGE1_VERDICT.json:92`; `STAGE1_REPORT.md:51`), ≈1.5220.
- Both are `<= 3x`; the report and verdict distinguish the exact-Q and integer-ceiling values explicitly (`STAGE1_REPORT.md:51`; `STAGE1_VERDICT.json:92-94`). The Lean `s3MedianSlackNum <= 3*s3MedianSlackDen` theorem is true (`artifacts/smollm2_seq_depth_cert.lean:168-169`).
- Caveat: both medians are computed over a bound whose per-layer epsilon is fitted to the same empirical curve (P0-1), so the parity of the two slack values does not make the certificate scientifically meaningful.

Cross-file parity.
- Real metrics match the report/verdict to displayed precision: S0 `42.873683`, S1 `841559.098083`, S2 `87.40148`, S3 `88.38164`, S3_overfit `8449.257325`; OOD `11.971514`, `585997.791119`, `25.255181`, `39.68856`, `13054.368673` (`artifacts/pcwsc_seq_real_results.json:7-137,796-800`; `STAGE1_VERDICT.json:107-139`; `STAGE1_REPORT.md:40-44`). Diffs/KLs also match (`0.318666->0.316805`, KL `0.619653->0.652568`; OOD `0.479973->0.426942`, KL `0.723352->1.176366`).
- The concrete Lean cert arrays exactly match the JSON S3/S2 arrays: S3 empirical `[6506,8009,...,398393]`, S3 eps `[6512,1183,1212,381222,5...]` (`artifacts/smollm2_seq_depth_cert.lean:131-132`; `artifacts/pcwsc_seq_real_results.json:468-518`); S2 arrays likewise (cert lines 135-136; JSON lines 282-332). `s3TotalBits`/`s2TotalBits` `244500480` and `s1TotalBits` `244039680` match.
- `VerifyAxioms.lean` has 237 `#print axioms` entries (`lean/VerifyAxioms.lean:3-239`); `lean/axioms.log` has 237 no-axiom lines; `PCWSCSeqDepthCert.lean` has 237 `theorem` declarations. The concrete cert has 20 theorems and 20 log lines. Coverage is exact.
- The only exact-parity defects are the synthetic ratio last-digit differences (P2-4) and the “literal []” wording (P2-3); the real metrics, bit totals, cert arrays, theorem counts, and H5/overfit flags are consistent.

Bottom line: the Lean library is pure-`Init`, no `sorry`/`axiom`/`opaque`/`unsafe`, and the 237/20 axiom logs are consistent; the real-model measurements and H5 disclosure are honest. The audit still cannot pass because the central telescopic certificate is a data-fitted tautology (P0), and the verification harness has concrete bypasses around JSON constants, pure-Q AST, Lean lexing, and count-only Lean gates (P1).

session_id: local-4ce1dd8e0a6c020133a31fbfcc6d8d164c63a786b6d41ce24d35e38934b01af2
```
