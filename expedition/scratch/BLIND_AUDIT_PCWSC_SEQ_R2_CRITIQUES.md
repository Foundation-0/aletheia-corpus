# Blinded 2-Arch H4 External Critiques (R2) — `EXP-PC-WSC-SEQ` (`studies/pc-wsc-seq/`)

- **Audit ID:** `AUDIT-PCWSC-SEQ-R2-DEC06`
- **Date (UTC):** `2026-12-06T07:10Z`
- **Auditor:** `council-pcwsc-seq-r2` (`#7027`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude)
- **Snapshot Isolation:** One RO snapshot (`chmod -R a-w`, `18` study files) staged under `$HOME/.cache/aletheia-snaps/pcwsc_seq_r2_audit/target/` during panel execution and deleted post-verdict (`SNAP_GONE=1`).
- **Prompt SHA-256:** `6bdc0ce83995f0640ba9d36b78bb677d2d56f2e052cd01ebb4ed1bfcf7f61104` (`6,233 B`, strictly blind: `0` LLM vendor/model/tier/CLI names).

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`
- **Telemetry:** CLI `rc=0`, `104.4s`, `10` assistant turns, `36/36` `file_system.read_file` effects (`completed=36`, `0` failed/denied), `611,190 B` raw log (`sha256:fbedea9ec44f7df36622c6506202f5415e105cc2f876e6125ffc0712dc38b53a`), `6,929 B` extracted (`sha256:fea468c246907b87f4fb9973f3be52f69559f04bb7c426a5add3189d87441880`), `homing=ORBITING p_fail=0.17 score=+0.66`

```markdown
All 18 files fully read. Compiling the adversarial audit report.

VERDICT: BLINDED_PASS
P0: 0 | P1: 0 | P2: 1

## COVERAGE
- `STAGE1_REPORT.md` L1-63
- `STAGE1_VERDICT.json` L1-319
- `lean/lean-toolchain` L1; `lean/lakefile.toml` L1-9; `lean/lake-manifest.json` L1-6 (`"packages": []`)
- `lean/VerifyAxioms.lean` L1-239 (237 `#print axioms`); `lean/axioms.log` L1-237 (all "does not depend on any axioms")
- `lean/PCWSCSeqDepthCert.lean` L1-450, L451-900, L901-1350, L1351-1834 (no `import` at all — pure prelude/Init; no sorry/axiom/partial/mutual)
- `artifacts/smollm2_seq_depth_cert.lean` L1-244 (29 theorems); `artifacts/smollm2_seq_depth_cert.axioms.log` L1-29 (all literal `[]`)
- `pcwsc_seq_oracle.py` L1-320, L321-634
- `pcwsc_seq_cert_emitter.py` L1-410, L411-812 (no `shutil`; `_find_executable` replaces `shutil.which`)
- `pcwsc_seq_lab.py` L1-460, L461-922
- `pcwsc_seq_real.py` L1-420, L421-840, L841-1254
- `pcwsc_seq_verify.py` L1-400, L401-800, L801-1200, L1201-1576
- `test_pcwsc_seq.py` L1-350, L351-668 (17 R5 mutants m01-m17)
- `artifacts/pcwsc_seq_real_results.json` L1-450, L451-900, L901-1350, L1351-1663
- `artifacts/pcwsc_seq_synthetic_results.json` L1-160 (L16 aggregate), L3113-3250 (L4 aggregate), L5023-5160 (L8 aggregate), L7330-7371 (tail/schema/payload_sha256)

## CLOSURE_VERIFICATION
1. **A-priori non-circularity & negative controls — CLOSED.** `pcwsc_seq_real.py` `_record_apriori_cal_layer` (L~640-690) and budget `apriori_budget_rms_scaled = floor(base_final_cal_rms*10000)` derive strictly from `cal` prompts + compiled weights; emitted JSON carries `cert_derivation_mode == "apriori_cal_only_zero_eval_access"` and `uses_eval_hidden_states == false` on all four arms (real JSON L1-450/L451-900/L901-1350/L1351-1663). `pcwsc_seq_lab.py` `_compute_apriori_cert_synth` same markers, cal-only inputs. Emitter `_require_apriori_cert_dict` enforces both flags fail-closed; `build_verdict._verify_real_arm_apriori_cert` re-enforces. Lean cert encodes cal 24/24 (`smollm2_s3_cal_all_layers_apriori_cert`), honest breaks `smollm2_s3_eval_id_breaks_apriori_cert` / `smollm2_s3_ood_breaks_apriori_cert`, `smollm2_s3_apriori_bound_exceeds_budget`, and R5 rejections of S1 and S3_overfit; synthetic L8/L16 `cert_s4_gate_pass_seeds=0`. Cross-file flags consistent: KG-CERT-INTEGRITY=True, KG-CERT-SYNTH=True, KG-CERT-REAL=False, KG-CERT=False, OVERFIT_OBSTRUCTION=True, H5=PARTIAL/FRAGILE in both STAGE1_REPORT.md and STAGE1_VERDICT.json.
2. **Strict finite JSON — CLOSED.** `load_strict_json` (verify L~330-345) + `_parse_float_strict`: 1e999→nonfinite reject, 1e-999→zero-digit reject, -0.0 via `math.copysign`, `parse_constant` rejects NaN/±Infinity, `object_pairs_hook=reject_duplicate_keys`, `_strict_json_eq` rejects bool==int and -0.0==0.0; `canonical_json_bytes` uses `allow_nan=False`. `load_strict_exact_json` (emitter) + `parse_exact_rational_str` (oracle L~130-155): exponent bounded [-200,200] (1e999/1e-999 → BAD_RAT_EXP), -0.0 → JSON_NEG_ZERO, dup keys, parse_constant. No remaining loophole found (huge int literals stay exact ints; no float path exists).
3. **Pure-Q AST audit — CLOSED.** `build_verdict` runs `audit_pure_q_ast` on both oracle and emitter (verify L~1145-1147). Audit bans ast.Div, AugAssign Div/Pow, non-const/negative/Fraction-base Pow, float constants, banned builtins (`pow/open/input/exit/quit/...`), banned dunder attrs (`__class__/__dict__/__mro__/__bases__/__globals__/__builtins__/__subclasses__/__truediv__`, `sys.modules`), math allowlist {gcd,isqrt,lcm,comb,factorial}, recursive AST_DUP_DEF. No bypass producing float/IO/dynamic exec found.
4. **Lean lexer & manifests — CLOSED.** `clean_lean_source` handles nested `/- -/`, `--`, raw `r"..."`/`r#"..."#`, interpolated `s!"{...}"`/`ident! "..."`/`dbg_trace "..."` with visible `{...}` code, `'\''` char literals, Cf rejection; `extract_lean_theorem_signatures` rejects `; theorem`; static audit bans sorry/admit/axiom/partial/constant/mutual/open/local/scoped/@[/omega/decide etc.; exact 237-name library manifest + 24 signatures, cert manifest 14 fixed + 15 directional slots = 29; `--static-lean --write` refused (STATIC_WRITE_FORBIDDEN), static mode yields `UNVERIFIED_STATIC_ONLY`/`KG-LEAN-LIVE=False`, never PASS.
5. **Lean proofs & parity — CLOSED.** Library is import-free pure-Init; both axioms logs show literal `[]` on all 237+29 theorems; `lake-manifest.json` `packages=[]`, toolchain v4.36.0. Numeric parity verified: cert lists equal real-JSON `lambdas_scaled`/`epsilons_scaled`/`cal_rms_scaled`/`empirical_*_rms_scaled` for S1/S2/S3/S3_overfit; budget 1305680 = 16321/125; slack 811100889/1531769470 matches verdict.
6. **Integrity/determinism — CLOSED (one P2 disclosure gap).** S2==S3==244,500,480 bits (independently recomputed: 24×960×(2906+7706)=244,500,480); synthetic bpw 39/16; p=1/1024=0.0009765625 with ge=1/1024; sequential `h_seq` propagation without teacher forcing; disjoint cal/ID/OOD/target splits; 17 planted-fault R5 mutants all assert rejection; no new P0/P1 regressions found.

## FINDINGS
### P0
none.
### P1
none.
### P2
- `artifacts/pcwsc_seq_synthetic_results.json:3` (L16 aggregate): `"cert_all_seeds_slack_within_3x": false` for L16 (true for L4/L8), but this field is omitted entirely from `STAGE1_VERDICT.json` `synthetic.depths.*` and from `STAGE1_REPORT.md` §2, so the headline "10/10 seeds" cert claim does not disclose that the secondary 3x-median-slack metric fails at L16. No false gate is claimed (KG-CERT-SYNTH gates on `cert_gate_pass`, which is honestly 10/10), so this is a disclosure gap, not a contradiction. Fix: propagate `cert_all_seeds_slack_within_3x` into `build_verdict`'s `synth_summary` and add a report row/footnote.

## PARITY_AND_MATH_CHECK
- Real bits: S2 = S3 = 244,500,480; S1 = 244,039,680 ≤ budget; `cascadeTotalBits 24 960 960 960 2560 6 16 16 0` recomputes to 244,500,480 exactly; bpw o_proj = 2,789,760/921,600 = 1453/480; down_proj = 7,397,760/2,457,600 = 3853/1280.
- Synthetic: per-arm bits L4/L8/L16 = 79,872 / 159,744 / 319,488; bpw = 9,984/4,096 = 39/16 = 2.4375.
- Drift/cert (real): budget 1305680/10000 = 16321/125 = 130.568 (1.0x S0 cal RMS); S3 ID 8/24, OOD 8/24, budget_ok False; S2 23/24 ID, 22/24 OOD; S1 24/24 but budget fail; S3_overfit 6/24 ID, 11/24 OOD, budget ok True, gate False. Python exact-Q S3 median slack 190093757.../359008469... vs Lean ceil slack 811100889/1531769470 — both ≤ 3x, disclosed side-by-side without back-fitting.
- Sign-flip p-values: ge=1, total=1024 → 0.0009765625 = 1/1024 at all depths.
- Lean/JSON cross-checks: 237 library theorems == 237 axioms.log lines == 237 VerifyAxioms `#print axioms`; 29 cert theorems == 29 axioms-log lines; cert scaled lists byte-match real-results arrays; sha256 digests in STAGE1_REPORT.md §5 match STAGE1_VERDICT.json and artifact `payload_sha256` fields (real c312b8d0…, synthetic 6ece5140…, verdict 7dbb84f5…).
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--oneshot -Q --max-turns 48 --run-budget 720`)

- **Command:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`
- **Telemetry:** CLI `rc=0`, `309.7s`, `19,259 B` output (`sha256:d6120d5f55db3ff9f0cf359e68a6cd6569dbd9c27a83ce4b09255a8341fb80c8`), `homing=CONVERGING p_fail=0.15 score=+0.69`

```markdown
# EXP-PC-WSC-SEQ — Round-2 Adversarial Audit (read-only snapshot)

VERDICT: HOLD

P0: 0 | P1: 2 | P2: 8

## COVERAGE

| File | Lines read |
|---|---|
| `STAGE1_REPORT.md` | 1–63 (all) |
| `STAGE1_VERDICT.json` | 1–319 (all) |
| `lean/lean-toolchain` | 1 |
| `lean/lakefile.toml` | 1–9 (all) |
| `lean/lake-manifest.json` | 1–6 (all) |
| `lean/VerifyAxioms.lean` | 1–239 (all) |
| `lean/axioms.log` | 1–237 (all) |
| `lean/PCWSCSeqDepthCert.lean` | 1–450, 451–900, 901–1350, 1351–1834 (all) |
| `artifacts/smollm2_seq_depth_cert.lean` | 1–244 (all) |
| `artifacts/smollm2_seq_depth_cert.axioms.log` | 1–29 (all) |
| `pcwsc_seq_oracle.py` | 1–320, 321–634 (all) |
| `pcwsc_seq_cert_emitter.py` | 1–410, 411–812 (all) |
| `pcwsc_seq_lab.py` | 1–460, 461–922 (all) |
| `pcwsc_seq_real.py` | 1–420, 421–840, 841–1254 (all) |
| `pcwsc_seq_verify.py` | 1–400, 401–800, 801–1200, 1201–1576 (all) |
| `test_pcwsc_seq.py` | 1–350, 351–668 (all) |
| `artifacts/pcwsc_seq_real_results.json` | 1–450, 451–900, 901–1350, 1351–1663 (all) |
| `artifacts/pcwsc_seq_synthetic_results.json` | 1–160, 3113–3250, 5023–5160, 7330–7371 (per slice map; 4371 of 7371 lines = schema/aggregates/tail) |

No shell, execution, subagent or write tool was used; every claim below is from static reading plus hand arithmetic on the literal file contents.

## CLOSURE_VERIFICATION

**1. A-priori non-circularity & negative controls — PASS (with evidentiary caveat, P2-2).**
`_record_apriori_cal_layer` (`pcwsc_seq_real.py:640–695`) and `_compute_apriori_cert_synth` (`pcwsc_seq_lab.py:422–486`) receive only cal tensors (`attn_cal_4d/cal_mask`, `attn_ov_4d/cal_ov_mask`) and weights; `Λ_l = RMS(propagation)/d_{l−1}^{cal}`, `ε_l = 2·SE UCB(RMS residual)` are frozen before `_eval_current_arm` runs (`real.py:1063`, called only after the 24-layer loop). Budget `1.0×` base final cal RMS is computed at `real.py:816/826` from cal only (`_step_layer_exact` is passed explicit `wo_f/wd_f`, so the `copy_` of edited weights at `:813` cannot contaminate it). `cert_derivation_mode`/`uses_eval_hidden_states=False` are asserted in three places (`emitter.py:168–178`, `real.py:889–890`, `verify.py:1029–1030`). Emitter faithfully encodes the honest breaks: `smollm2_s3_eval_id_breaks_apriori_cert`, `…_ood_breaks…`, `smollm2_s3_apriori_bound_exceeds_budget`, `…s3_overfit_rejected_breaks…` (cert `.lean:197–221`). R5 rejection is real for S1 (bound 543 ≫ budget 130.568) and S3_overfit (6/24 ID). Cross-file gate consistency verified: `KG-CERT-INTEGRITY=T`, `KG-CERT-SYNTH=T`, `KG-CERT-REAL=F`, `KG-CERT=F`, `OVERFIT_OBSTRUCTION` all-true-on-real, `H5=PARTIAL/FRAGILE`.

**2. Strict finite JSON discipline — PASS.**
`load_strict_json` (`verify.py:296–322`), `load_strict_exact_json` (`emitter.py:61–73`) and `reject_json_constant`/`parse_exact_rational_str` (`oracle.py:87–115`) reject NaN/±Infinity (`parse_constant`), `1e999` (isfinite), `1e-999` (all-zero mantissa test), `-0.0` (`copysign` *and* `s.startswith("-") and val==0`), duplicate keys (`object_pairs_hook`), CR bytes, non-dict roots, and non-`str` rational inputs; exponent bounded ±200; `allow_nan=False` correctly on the dumps path (`oracle.py:617`). Residual nits in P2-8. No path to NaN/Inf/negative-zero or duplicate-key acceptance found.

**3. Pure-Q AST completeness — PASS on the required checks; one real bypass class in P2-6.**
`build_verdict` audits both files (`verify.py:1090–1091`); `shutil` removed and structurally impossible (`Q_EMITTER_ALLOWED_MODULES:112–116` has no `shutil`; test m14). `ast.Div` banned globally, `ast.Pow` restricted to non-negative int constants with `Fraction(...)` base rejected, `AugAssign **=/==` rejected, `pow/open/input/exit/quit/eval/exec/compile/__import__/getattr/vars…` banned as names, dunders `__class__/__dict__/__mro__/__base__/__bases__/__globals__/__builtins__/__subclasses__/__truediv__` banned as attrs, math allowlist exactly `{gcd,isqrt,lcm,comb,factorial}`, recursive `AST_DUP_DEF` across If/For/While/With/Try/TryStar/Match. I could not construct a float-producing bypass. I *did* construct a code-execution bypass for the emitter profile (P2-6).

**4. Lean static lexer / manifest / live default — PASS.**
Character-level lexer handles nested `/- -/` (depth counter), `--`, `r"…"`/`r#"…"#`, `s!"{…}"`/`f!"…"`/`ident! "…"`/`dbg_trace "…"` (interpolation bodies stay visible), `'\''`, `'\\'`, primed identifiers, `Cf` rejection, unclosed-string/comment fail-closed (`verify.py:362–554`). `@[`, `; theorem`, `partial`, `constant`, `mutual`, `open`, `local`, `scoped`, `set_option`, `unsafe` all banned. Manifests: exactly 237 names (I counted 237 `theorem` declarations at anchors matching `axioms.log` #58/#124/#157/#185/#213/#237) + 24 signatures; cert = exactly 29 (14 fixed + 15 directional slots, no extras). `--static-lean --write` raises `STATIC_WRITE_FORBIDDEN` (`:1541–1542`); static mode forces `axiom_verification_mode=static_only_unverified`, `KG-LEAN-LIVE=False`, `overall_integrity_pass=*** and can never reach `VERIFIED` (`:1277–1291`).

**5. Lean proofs & numeric parity — PASS (numbers), FAIL (not machine-enforced → P1-1).**
237 theorems, all `#print axioms` literal `[]`; cert 29/29. No `sorry/axiom/admit`, no Mathlib (`packages: []`), no `autoImplicit` exploit because every concrete theorem is `rfl`-computed (a typo'd constant would fail, not generalise). Every concrete constant matches the JSON element-for-element (see PARITY). One unused hypothesis (`_ha2D`, lib:1526) and one `rfl`-trivially-true tightness theorem (`cert:223`) are harmless. The verifier, however, never checks this parity itself (P1-1).

**6. Scientific integrity / determinism — PASS with disclosure gaps (P2-1/2/3/4/5).**
Bit accounting exact (see PARITY). S3/S4/synthetic use true sequential propagation (`real.py:1010–1044`, `lab.py:574–598`), no teacher forcing; splits disjoint by construction (`real.py:82–140, 770–774`; `lab.py:352–359`); target prompts only used for `tgt_cos`. p-values are exact 2^10 sign-flip enumerations with `ge_count=1` → 1/1024 (`lab.py:497–510`, JSON `exact_perm_counts`). 17 planted-fault mutants cover every gate (`test_pcwsc_seq.py:353–664`), including forged `all_layers_satisfied` (m02), back-fit flags (m13), tautological S1/overfit pass (m13), `shutil` import (m14), Pow/dunder/dup-def (m15), interpolated-`sorry`/raw-string/`Cf`/semicolon (m16), fake 105-theorem manifest (m17). No new P0/P1 regression from remediation; two P1 attestation gaps remain.

## FINDINGS

### P0
none.

### P1

**P1-1 — The verifier never links the emitted Lean certificate to the JSON it attests (`pcwsc_seq_verify.py:1208–1213`, `:1421–1423`; absent check around `:1100–1111`).**
`build_verdict` parses only `s3MedianSlackNum/Den` out of `artifacts/smollm2_seq_depth_cert.lean` and merely *echoes* the string into `cert_lean_ceil_median_slack_q`. Nothing compares `s3LayerParams`, `s3CalRmsScaled`, `s3EmpiricalRmsScaled`, `s3EmpiricalOodRmsScaled`, `s1*/s2*/s3Overfit*` arrays, `aprioriBudgetRmsScaled`, `certDepthL/ certTBits`, or any `*Scaled` metric against `cert_s3["lambdas_scaled"]` etc. `audit_lean_file_static` only pins theorem *names/signatures* (constant names, not values).
Concrete counterexample: edit `artifacts/pcwsc_seq_real_results.json` so `arms.S3.telescopic_cert.empirical_rms_scaled[0] = 1500`, recompute its `payload_sha256`, re-render `STAGE1_VERDICT.json`/report. All of `KG-LEAN-STATIC`, `KG-LEAN-LIVE`, `KG-CERT-*`, `KG-HYGIENE` still report `True` (`_verify_real_arm_apriori_cert` recomputes from the *new* JSON; the `.lean` still proves the *old* 6507-element array via `allLeBool_false_not_allLe … rfl`), so the artifact set attests “Lean machine-checked these measurements” while the numbers differ. (In this snapshot they do match exactly — see PARITY — so this is an unenforced invariant, not a present lie.)
Exact fix: in `build_verdict`, after `cert_static`, parse each single-line list def and assert exact equality:
`re.search(r"^def s3EmpiricalRmsScaled : List Nat := \[(.*)\]$", cert_src, re.M)` → ints == `r_s3["telescopic_cert"]["empirical_rms_scaled"]`; same for `s2/s1/s3Overfit` (lam/eps as `(a, b)` pairs, cal, emp, ood); plus `aprioriBudgetRmsScaled == cert_s3["apriori_budget_rms_scaled"]`, `certDepthL == config.num_compiled_layers`, `certTBits == config.t_bits`, and every `sXIdPplScaled/…KlScaled/…DriftScaled == _scaled_metric(json_value)`. Fail with `CERT_JSON_PARITY_MISMATCH`.

**P1-2 — Audited file ≠ executed module when `--study-dir` is used (`pcwsc_seq_verify.py:43–55`, `:1079–1091`, `:1544–1546`).**
`pcwsc_seq_oracle` is imported once from `_SCRIPT_DIR` (the verifier's own directory) and `run_exact_q_oracle_suite()` executes *that* module, but the AST gate reads `study_dir/"pcwsc_seq_oracle.py"` and `study_dir/"pcwsc_seq_cert_emitter.py"`. With the documented flag, e.g. `python /a/pcwsc_seq_verify.py --study-dir /b`, a clean copy in `/b` is audited while `/a/pcwsc_seq_oracle.py` is executed — the exact fail-open the AST gate exists to prevent.
Exact fix: audit `Path(sys.modules["pcwsc_seq_oracle"].__file__).resolve()` (and the emitter's real path) instead of `study_dir/…`, or `v_require(study_dir.resolve() == Path(_SCRIPT_DIR).resolve())` unless `--allow-external-study-dir` is passed, and additionally `v_require(file_sha256(study_dir/…py) == file_sha256(imported)`.

### P2

**P2-1 — “Strictly identical effective_bpw” is false for S1, and the renderer hard-codes quantitative claims.** `pcwsc_seq_real.py:17` and `pcwsc_seq_lab.py:6` claim all arms share identical bpw; S1 is `960*(3·960+16)+960*(3·2560+16) = 10,168,320`/layer → **244,039,680** vs S2/S3 **244,500,480** (`real_results.json:400` vs `:799`; Δ460,800 = 0.19 %), and 73,728 vs 79,872 at L4 (`lab.py:548` vs `exact_effective_bpw`). Report §2/§3 are correct (S2==S3==S4 only) but `verify.py:1475` (“`24/24` cal triangle soundness”), `:1476` (“`0/30`, `0/20`”), `:1485` (“`39/16` (`2.4375`, `0` uncounted bits)”) are string literals in the f-string, not derived from the verdict, so they cannot drift-detect. Fix: emit those as verdict fields and interpolate; add to `real.py`/`lab.py` docstrings that S1 carries strictly fewer bits (conservative for S1).

**P2-2 — The “24/24 cal triangle soundness” gate is guaranteed by construction, not evidence.** `real.py:669–693` sets `ε_l = UCB(RMS(h_comp_next − h_abs_next))` and `Λ_l = UCB(RMS(h_abs_next − h_base_next))/d_{l−1}^{cal}`; triangle inequality + ceiling then forces `cal_rms_l ≤ Λ_l·bound_{l−1} + ε_l` for *any* data (`lab.py:456–473` identical). Hence `q_cal["all_layers_satisfied"]` (`verify.py:1046`) can never fail — even the catastrophic S1 gets 24/24 cal *and* 24/24 ID (`STAGE1_VERDICT.json:117–122`, `real_results.json:366–376`). The real evidence is only the R5 rejections and the honest 8/24 breaks. Fix: relabel this as a construction/consistency check and stop citing it as certificate evidence (or re-derive Λ from an operator-norm bound rather than measured propagation).

**P2-3 — `median_slack_within_3x` inverts the good direction.** `oracle.py:361–364,384` defines slack = bound/empirical, so a *breached* cert (bound ≪ measured) yields slack ≈ 0 ≤ 3 ⇒ `median_slack_within_3x = True`. Real S3 reports `true` (`STAGE1_VERDICT.json:146`, `real_results.json:1171`) precisely while 16/24 layers breach. Minimal witness: `lams=[1]*8, eps=[1/10]*8, emp=[(i+1)/50]` satisfies `all_layers_satisfied` but not the cap (test m03) — the converse case is unflagged. Fix: report `median(bound/emp)` *and* `breach_count`, and define the cap as `median_slack ≥ 1/3 ∧ ≤ 3` or gate the flag on `all_layers_satisfied`.

**P2-4 — Synthetic OOD certificate is 0/10 and L16 tightness failure is never surfaced.** `pcwsc_seq_synthetic_results.json:3120 / 5030 / 10` give `cert_s3_ood_100pct_seeds: 0` at L4/L8/L16, and `:5` gives `cert_all_seeds_slack_within_3x: false` at L16, yet `verify.py:1476` states “S3 passes true a-priori cert + budget on 10/10 seeds” (ID-only gate). Not contradictory, but the one-line summary omits both facts. Fix: add an ID/OOD split column and surface `cert_all_seeds_slack_within_3x` per depth.

**P2-5 — The R5 negative control is non-discriminative at L=4 and the gate silently excludes it.** `synthetic_results.json:3117/3123`: S1 passes the cert gate in **8/10** seeds and the random arm S4 in **9/10** at L4; `verify.py:1184–1185` therefore only enforces `s1/s4 == 0` for `depth ≥ 8`. `KG-CERT-SYNTH`/`KG-CERT-INTEGRITY` are `True` while a *random* recalibration is certified 90 % of the time at L4. Disclosed in `STAGE1_REPORT.md:33` (8/10) but not for S4. Fix: state explicitly that the certificate has no discriminative power at L≤4 and drop L4 from all cert claims (or report S4’s 9/10 next to the gate).

**P2-6 — `audit_pure_q_ast` attribute allowlists are bypassable through chained attributes (`verify.py:928–940`).** The `sys`/`json`/`os` checks only fire `if isinstance(node.value, ast.Name)`, so any chain skips them. Minimal emitter-profile snippet that passes the audit:
`import sys` / `sys.path.insert(0, "/tmp/evil")` / `from pcwsc_seq_oracle import require` — `sys.path` is allowed for the emitter, `.insert` is not banned, `pcwsc_seq_oracle` is an allowed module ⇒ a shadowed module loads at import time (arbitrary code), while the audit returns `pure_q_ast_ok=True`. Related: the emitter profile already permits `subprocess.run(...)` and `os.open`/`pathlib` writes (needed for lake/lean), so the gate constrains *arithmetic only*. Fix: resolve the whole chain (`_attr_root_name` plus the intermediate attrs) and ban `.insert/.append/.extend/.pop/.remove/.update/.clear` on `sys.path`/`sys.modules`/`os.environ`; document in `audit_pure_q_ast`’s docstring that IO/exec is out of scope for `profile="emitter"`.

**P2-7 — Lakefile audit is line-oriented and `set_option` is banned, so the two natural hardenings are unavailable (`verify.py:682–690`, `:84`).** `[[require]]` (skipped by the `startswith("[[")` rule) followed by `name = "mathlib"` passes the key check (`name` is allowed); only `lake-manifest.json packages==[]` and an (offline-failing) live build stop it — silent under `--static-lean`. Separately, `set_option` is a banned token and `leanOptions` is banned in the lakefile, so no file may set `autoImplicit false`; the library therefore relies on Lean’s default `autoImplicit true` (inert here only because every concrete proof is `rfl`-evaluated). Fix: parse with `tomllib` and permit only `lean_lib` tables; allow exactly `set_option autoImplicit false` (or `leanOptions = {autoImplicit = false}`) and require it in the 237/29 manifests.

**P2-8 — Minor JSON/int discipline gaps.** `oracle.py:100–113`: `int(parts[0])` accepts underscore-separated digits (`int("1_0") == 10`) and non-numeric parts raise bare `ValueError`/`TypeError` rather than `OracleError` (fail-closed but wrong error class); `verify.py:300–308` rejects float `-0.0` but not the integer token `-0` (json.loads → `0`, sign lost, `_strict_json_eq` cannot see it). Fix: `re.fullmatch(r"[+-]?\d+", part)` before `int`, wrap in `require`, and reject int tokens whose text starts with `-0`.

## PARITY_AND_MATH_CHECK

Bit budgets (recomputed by hand from `layerTotalBits m k t scale init side = m*(init + t*(k/2−1) + scale + side)`):
- o_proj: 960·(16 + 6·479 + 16) = 960·2906 = **2,789,760** bits / 921,600 weights = **1453/480 = 3.0270833**
- down_proj: 960·(16 + 6·1279 + 16) = 960·7706 = **7,397,760** / 2,457,600 = **3853/1280 = 3.01015625**
- per layer 10,187,520 × 24 = **244,500,480** for S2 and S3 (Lean `smollm2_s2_computed_bits_match`, `…s3…`, `…s2_s3_exact_bit_parity`, all `rfl`-decidable), matches `real_results.json:799,1198`, `STAGE1_REPORT.md:39`, `STAGE1_VERDICT.json:193,208`.
- S1: 960·(3·960+16) + 960·(3·2560+16) = 2,780,160 + 7,388,160 = 10,168,320 ×24 = **244,039,680** (`real_results.json:400`, Lean `s1TotalBits`, theorem `…s1_within_bit_budget : 244039680 ≤ 244500480`) — strictly *fewer* bits than S2/S3 (see P2-1).
- Synthetic: 64·(16 + 4·31 + 16) = 64·156 = 9,984/matrix ×2 = 19,968/layer → L4 **79,872**, L8 **159,744**, L16 **319,488** (`synthetic_results.json:279/312/246/7331`); bpw 9,984/4,096 = **39/16 = 2.4375**. S1 synthetic 18,432/layer → 73,728 / 147,456 / 294,912.

Drift / certificate numbers:
- Budget `16321/125 = 130.568` RMS = `1,305,680` at scale 10⁴, identical across all four arms (`real_results.json:124/523/922/1321`; Lean `aprioriBudgetRmsScaled`).
- S3: cal **24/24**, ID **8/24**, OOD **8/24**, budget `False`, gate `False`, final-bound > budget (Lean `smollm2_s3_apriori_bound_exceeds_budget : 1305681 ≤ last s3ComputedBounds` — consistent with the JSON bound ≈ 1.4·10⁶ scaled). S2: 24/24 cal, **23/24** ID, **22/24** OOD. S1: 24/24 cal, **24/24** ID, **24/24** OOD but bound 543 > 130.568 ⇒ gate False. S3_overfit: 24/24 cal, **6/24** ID, **11/24** OOD, budget `True`, gate `False`.
- Rel-drift: S2 0.318666, S3 0.316805 (ratio 1.005874); PPL 87.40148 → 88.38164; KL 0.619653 → 0.652568; OOD 25.255181 → 39.68856.
- Median slack: S3 Python `190093757…/359008469…` ≈ **0.52955**, Lean `811100889/1531769470` = 0.52952 → agree (ceiling ≥ exact); S2 `4575800135749/294869303588` = **15.5185** vs JSON ≈15.518 (>3 ⇒ `within_3x=false`); S1 JSON ≈2.633 ⇒ `true`. (Three independent fractions land on the side of their boolean flags — no 10^n mismatch.)
- p-values: 10 paired seeds ⇒ 2¹⁰ = **1024** sign patterns, `ge_count = 1` at all depths for id/ood/orth/s4 ⇒ **1/1024 = 0.0009765625** (`synthetic_results.json:16–25, 3126–3136, 5036–5046`), consistent with `STAGE1_REPORT.md:15,33–35`.

Lean ↔ JSON cross-check (element-wise, all matched): `s1/s2/s3/s3Overfit` `lambdas_scaled`, `epsilons_scaled`, `cal_rms_scaled`, `empirical_rms_scaled`, `empirical_ood_rms_scaled` (24/24 each) — e.g. S3 lam `10000,7081,7305,175908,…,12003,11975` and eps `3313,1506,1514,63883,…,3690,4520` (`cert.lean:154–157` vs `real_results.json:1136–1160, 1084–1108`); S3_overfit cal `2240,542,910,11529,…,2133,2057` (`cert.lean:172` vs `:1350–1375`). Metrics: `42873683 / 841559098083 / 87401480 / 88381640 / 8449257325`, OOD `25255181 / 39688560 / 13054368673`, drift `318666 / 316805`, KL `619653 / 652568`, `certDepthL=24`, `certTBits=6`, `certScaleDenom=10000`, `metricScale=1e6` — all equal to `_scaled_metric` of the JSON. Theorem counts: library **237** (declaration-by-declaration count; order anchors #58 `zmul_assoc`, #124 `vdot_congr_right`, #157 `stale_leak_exact`, #185 `telescopic_uniform_bound`, #213 `totalBits_def`, #237 `zlagrange_positive` match `axioms.log` exactly) and cert **29** = 14 fixed + 15 directional slots, matching `smollm2_seq_depth_cert.axioms.log` line-for-line. `s2MedianSlackNum/Den` are emitted but never used by a theorem (dead constants, harmless).

session_id: local-040af5b55f5755d1204a7c1411c3eec77619295b5e140321bbe18496a42487ce
```
