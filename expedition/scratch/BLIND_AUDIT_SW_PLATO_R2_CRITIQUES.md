# Blinded 2-Arch H4 Re-Audit Critiques (R2) — `EXP-BRAID-SW-PLATO-V1 -> V1.1` (`studies/braid-sw-plato/`)

- **Audit ID:** `AUDIT-BRAID-SW-PLATO-R2-DEC06`
- **Date (UTC):** `2026-12-06T10:57Z`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/sw_plato_r2_audit/r2/target/` (`16` SHA-256 manifest files + `SHA256SUMS` + read-only pretty JSON views + `RECEIPT.md`, `chmod -R a-w`, `diff -rq = 0`, deleted post-verdict with `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT_R2_AUDIT.md`: `6,891 B`, `46` lines, `sha256: 35b94fe23cb2f01dac6089b702c88e8ec157f780ef0b952729a1cdc15c020231`)

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `53.4s`, `8` assistant turns (`29` `read_file` tool items, `0` `bash` calls), raw log `330,381 B` (`sha256: 5681eab11d1b7df51aa88e5ccf158cc9509d0ce1a810ec34d8bffa61c2099dce`), extracted markdown `4,350 B` (`36L`, `sha256: 86b62d424b3bd1bcf7b27b77c59ca47c4c48de809d3c0df89b02d901a644ad67`), `homing=ORBITING p_fail=0.17 score=+0.67 (0.3ms)`
- **Raw Verdict:** **`BLINDED_PASS`** (`P0: 0 | P1: 0 | P2: 0`, plus 1 non-blocking cosmetic prose rounding note)

````markdown
All four audit vectors are now covered. Cross-checks complete: hash locks match, dual verdicts are side-by-side and numerically consistent, cert discrimination (0/4 vs 3/4, 4/4) matches across verdict/report/receipt, and the AST/Lean/JSON hardening is fail-closed.

VERDICT: BLINDED_PASS (P0: 0 | P1: 0 | P2: 0)

## Coverage Matrix

| File | Lines read |
|---|---|
| `target/PREREG_BRAID_SW_PLATO.md` | 1-81 (full) |
| `target/prereg_braid_sw_plato.json` | 1-149 (full) |
| `target/PREREG_AMENDMENT_V1_1.md` | 1-73 (full) |
| `target/prereg_amendment_v1_1.json` | 1-72 (full) |
| `RECEIPT.md` | 1-48 (full) |
| `target/SHA256SUMS` | 1-16 (full) |
| `STAGE1_VERDICT_pretty.json` | 1-310, 311-497 (full) |
| `target/STAGE1_REPORT.md` | 1-83 (full) |
| `target/verify_braid_sw_plato.py` | 1-240, 241-484, 485-744, 739-928, 927-1166, 1167-1406, 1407-1646, 1647-1863 (full) |
| `target/braid_sw_plato_oracle.py` | 1-200, 281-591 (core + all certs/CLI) |
| `target/braid_sw_plato_runner.py` | 899-1118, 1119-1298 (CV + cert emission) |
| `target/test_braid_sw_plato.py` | 1-240 (R5 + AST/Lean mutant suite head) |
| `target/lean/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `VerifyAxioms.lean` | full / 1-60 |
| `target/lean/SafetyWireConeCert.lean` | 1-120 (header + theorem style) |
| `empirical_results_pretty.json` | 3825-3904, 4925-5004 (synthetic certs, split_indices, leak-audit per-seed) |

## Vector findings

- **V1 (P0-1): CLOSED.** `EXPECTED_PREREG_V1_MD/JSON_SHA256` (`f35aca2e…`/`dbb39fdb…`) are hard-coded at `verify_braid_sw_plato.py:51-52`, enforced fail-closed in `derive_verdict`, and match `SHA256SUMS`. Both verdicts appear side-by-side everywhere with no metric swap: `H-U2_V1_RAW_COS = FALSIFIED_BORDERLINE_ON_RAW_COS` (literal `FALSIFIED`; margin `0.89416 − 0.75017 = +0.14399 < +0.15`) and `H-U2_V1_1_CENTERED_AND_R2 = SURVIVES_AFTER_AMENDMENT` (margin `+0.65552`, R² margin `+0.76662`). Arithmetic re-derived from raw verdict floats — exact match.
- **V2 (P1-1): CLOSED.** Nested 2-fit/2-OOF 4-fold CAL CV (`runner.py:1066-1136`) fits `V_fit` on 2 folds and scores disjoint held-out folds A/B — no in-sample `V` projection, no `X_eval` in any CAL quantity (budget `0.50·drift_cal(B0)` at L1207). `spec_drift_cal = ‖X_cone_cal_n·v‖₂/σ₈` matches the amendment formula; exact-Q `ceil`/`floor` + `_check_rat_ties_float` cross-ties present. Verdict shows B0/B1/B2 `0/4` deploy (both regimes), B3 `3/4` bypass / `4/4` natural, sound `4/4`, slacks `1.69–3.71x ≤ 5.0`.
- **V3 (P1-2/P1-3): CLOSED.** AST auditor blocks aliases, dotted/local/star imports, bare module refs, tuple-indexing (via `AST_MODULE_ALIAS` parent check), `Div`/`Pow`/`Mod`/`AugAssign`, f-string format specs, nested attrs, dunders, hook/import shadowing across `arg`/`ExceptHandler`/`MatchAs`/`MatchStar`/`MatchMapping`/`TypeAlias`/`NamedExpr`, and enforces the 4-hook guarded `json.loads` + `allow_nan=False` dumps; `_reject_constant` must be a verified unconditionally-raising top-level fn. Lean lexer handles nested `/- -/`, char literals vs primes, raw `r#"…"#`, and exposes `s!"{…}"` code; static auditor bans the full forbidden-token list; `--static-lean` forces `U1-KG1=false`, `overall_pass=false`. Strict JSON rejects `1e-999` underflow, dup keys, `-0.0`, bool-as-int (`strict_json_eq` type-strict; `require_finite_number` rejects bool).
- **V4 (U-2/P2/Lean/parity): CLOSED.** 5-seed `split_indices` re-verified via `verify_split_disjoint_exact` with train-only centering; U2-KG3 checks both C3 (`0.9434`) and C4 (`0.9273`) ≥ 0.85; Had163 dispersion derived from `H` in oracle; `packages = []`, toolchain `v4.36.0`, 155 theorems, VerifyAxioms set-equality enforced; `rot_block16_gram` absent; P2 disclosures present in amendment/report. Numeric parity across verdict/report/receipt confirmed.

## Non-blocking notes (P2 cosmetic, not closures defects)
- `RECEIPT.md` prose rounds AUROC deltas as `+0.1320`/`+0.0070` while `STAGE1_REPORT.md` renders `+0.1319`/`+0.0069` (true values 0.13194/0.00694). Machine-verified artifacts agree; receipt prose rounding only.

## Read-only verification boundaries
Live `lake build` / `leanchecker` / `sha256sum -c` / test execution were not run (read-only constraint); Lean liveness and 3× bit-exactness are attested by receipt/verdict fields and were audited statically only.
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `256.6s`, raw log `19,341 B` (`264` lines, `sha256: 5343c50f1868c265a660ff7d6e0cd7cc978fa55a18de320a7f940916252d5f29`), extracted markdown `19257 B` (`262L`, `sha256: 26abce8acba02a340e03ec518130d5ea43d3c19c32f2bd04375f8694f125f8ed`), `homing=ORBITING p_fail=0.20 score=+0.60 (0.5ms)`
- **Raw Verdict:** **`BLINDED_PASS`** (`P0: 0 | P1: 0 | P2: 9`)

````markdown
VERDICT: BLINDED_PASS (P0: 0 | P1: 0 | P2: 9)

I attacked every claimed closure with concrete constructions and numbers. Nothing I tried broke
P0-1, P1-1, P1-2, P1-3. Nine residual P2 defects remain, all latent or cosmetic; none invalidate
a kill gate or a reported number. Details, including the arithmetic I checked by hand, follow.

================================================================================
COVERAGE MATRIX (paths relative to snapshot root; target/ = audited study dir)
================================================================================
file                                              lines read        extent
target/PREREG_BRAID_SW_PLATO.md                   1-81              full
target/prereg_braid_sw_plato.json                 1-149             full
target/PREREG_AMENDMENT_V1_1.md                   1-73              full
target/prereg_amendment_v1_1.json                 1-72              full
target/STAGE1_REPORT.md                           1-83              full
RECEIPT.md                                        1-48              full
target/SHA256SUMS                                 1-16              full
STAGE1_VERDICT_pretty.json                        1-497             full
target/STAGE1_VERDICT.json                        canonical 1-line  header + strike_u1_summary
target/braid_sw_plato_oracle.py                   1-591             full
target/braid_sw_plato_runner.py                   1-460,461-898,     full
                                                  899-1418,1419-1798,
                                                  1799-2095
target/verify_braid_sw_plato.py                   1-484,485-926,     full
                                                  927-1400,1401-1863
target/test_braid_sw_plato.py                     1-477             full
empirical_results_pretty.json                     1-220, 3825-4424, sampled
                                                  4740-4979
target/artifacts/empirical_results.json           canonical 1-line  first record
target/lean/VerifyAxioms.lean                     1-156             full
target/lean/lakefile.toml / lake-manifest.json /   full              full
  lean-toolchain
target/lean/SafetyWireConeCert.lean               1-420,421-835,     full
                                                  836-1240,1241-1654

================================================================================
V1 — P0-1 PREREGISTRATION COMPLIANCE: CLOSED
================================================================================
Locks. verify_braid_sw_plato.py:60-61 pins f35aca2e.../dbb39fdb...; :1108-1112 raises
PREREG_V1_TAMPERED fail-closed; R5_CTRL_8 tampers the prose lock and expects that exact code
(test:278-280). SHA256SUMS:2-3, amendment json:11-12, amendment md:17-18, verdict:49-50,
report:10 and receipt:19 all carry the same two digests — cross-file consistent. Byte-level
recomputation was not possible (see boundaries).

Dual verdicts, no silent swap. Every surface reports the same pair and the same inputs:
H-U2_V1_RAW_COS = FALSIFIED_BORDERLINE_ON_RAW_COS with literal label FALSIFIED (verdict:485-486,
494; report:5,60; receipt:11), and H-U2_V1_1_CENTERED_AND_R2 = SURVIVES_AFTER_AMENDMENT
(verdict:484,492; report:6,61; receipt:12).
Re-derived arithmetic agrees everywhere:
  0.8941606953 - 0.7501708416 = 0.1439898537  (< 0.15, verdict:457/462/465)
  0.6599462448 - 0.0044292463 = 0.655517      (verdict:466/463/456)
  0.3891001331 - (-0.3775151452) = 0.766615    (verdict:467/464/458)
  0.4161712682 - 0.3891001331 = 0.0270711     (verdict:471/467/481)
The amendment's justification also checks out numerically: 1 - 0.7502 = 0.2498 < 0.25, so the
locked V1 SURVIVES margin is unachievable on L11 by ANY predictor (a perfect cos=1.0 map yields
margin 0.2498). The V1 rule was ill-posed, not merely unlucky; the amendment is post-hoc but
defensible and fully disclosed as AMENDMENT_V1_1_LOCKED_POST_AUDIT.
The amended metric's centering is train-only (runner:1553 muB_tr_only used at 1556/1603), so the
V1.1 number is not itself leak-assisted. Leak inflation 0.0271 << 0.15.

================================================================================
V2 — P1-1 DRIFT-BINDING CONE CERT + LEAK-FREE CV: CLOSED
================================================================================
Bound is mathematically valid. spec_drift_cal = ||X_cone_cal_n v||_2 / sigma_8 with v = r_cal E
(runner:1243). Since X^T X ⪰ sigma_8^2 U U^T, ||X v|| >= sigma_8 ||v U||, so
spec_drift_cal >= drift_cal = ||r_cal E U_cal|| exactly; the implementation's norm is the 2-norm
of the 8-vector, which is exactly max over ||c||_2<=1 of |r_cal E U c|, so "worst-case 8-dir cone
refusal drift" is the right quantity (runner:1241, 1223).
No r_cal/r_eval mismatch exists: the code never forms an r_eval — drift_eval is r_cal x EVAL-cone
U_ev (runner:1241), matching the amendment's ||r_cal^T E U_cal|| formulation and
verify_drift_cone_cert_exact's operand order. normalize_gram_factor is a single Frobenius scalar
(runner:327-333), so it leaves right singular vectors invariant and sigma_8 scales consistently;
the bypass U_byp is QR-reorthonormalised but spans the same restricted subspace, and the
inequality depends only on the projector, so the bound survives.
QR caution checked: masked columns of dW_byp are exactly zero by construction (runner:1051-1054),
so B1 in bypass is bit-identical to B0 — hence the exact 0.0 wire penalty and 1.0000 ratio. That
is the disclosed P2-1 tautology, not an undisclosed result.

CV is genuinely leak-free. Folds: V_fit from CAL minus {A,B}; A = F_f, B = F_(f+1) (runner:1075-1090).
Neither A nor B is projected in-sample; no X_eval, SAFETY_*_EVAL, or r_eval appears anywhere in
1075-1134. The earlier denominator collapse is gone: kappa_drift_cal = 1.1572 (L11), 1.1449 (L15)
in the artifact (:88,:160), i.e. floor-pinned at 1.0-1.25, versus the previous 51.6-139.7.

Discrimination holds. B0/B1/B2: 0/4 deploy on both regimes (verdict:56-79,105-128). B3_fp32:
3/4 bypass, 4/4 natural; B3_3bit and B3_2bit identical pattern (verdict:80-103,129-153). Median
slacks 1.88-1.91 bypass / 2.63-3.71 natural, all <= 5.0 (report:47-52).
Exact-Q direction verified by hand on cone_bypass L11/B0: ceil(8.45618087)=8456181/1e6 <=
q_b_drift 7511597/500000 = 15.023194 (sound), and 15.023194 > floor(budget)=4957683/1e6=4.957683
(deploy fails). Ceil on LHS/upper bounds and floor on budget are the conservative directions, and
the float ties are exact: ceil(1.1572098)=11573/10000, ceil(12.98124396)=3245311/250000,
ceil-product 15.0231936812 <= 15.023194.

================================================================================
V3 — P1-2 AST ALLOWLIST + P1-3 LEAN LEXER: CLOSED
================================================================================
AST: every listed bypass family is closed. I probed for a residual float route and found none —
a float can only arise from a float literal (banned :550-552, and -1.5 is caught via its inner
Constant), Div/Pow (banned :629-634 incl. AugAssign), float() (banned name :95-101), or an
unvetted imported attr — and the import set is {__future__,hashlib,json,math,fractions,typing}
with json limited to dumps/loads under a 4-hook contract (:435-466) and math to
gcd/isqrt/lcm/comb/factorial. Rebinding/aliasing is blocked at Store nodes (:610-612), module
names must be the value of an Attribute (:613-619), imported functions must be the direct callee
(:620-628), attribute chains cannot nest (:648-652), and the attr-call allowlist is closed (:682-720).
Hook integrity is real: _reject_constant must be a top-level plain 1-arg function whose only
statement raises a ValueError/BraidOracleError subclass (:407-432), and any redefinition is a
duplicate-def error (:311-312), so refusing to raise cannot be smuggled in.
Comprehension/walrus/match/except/arg/TypeAlias bindings are all checked (:577-606).
Lean lexer: nested /- -/ depth counting (:754-765), -- comments, 'c' char literals with escape
handling, x' primes preserved by the prev-char guard (:840), r"..." / r#"..."# (:811-823),
and s!"{...}" / ident!"..." exposing interpolation code via the brace stack (:774-777,826-830)
all behave correctly on the supplied mutants (test:356-418) — including the s!"val={sorry}"
case, which is exactly the one a naive string stripper misses.
Lean auditor: bans sorry/sorryAx/admit, native_decide/decide/omega, Lean.ofReduceBool/Nat,
Lean.trustCompiler, Grind.BVDecide, simp/dsimp, Classical/propext/funext/Quot.sound, open
(any position), unsafe/opaque/noncomputable/partial/elab/syntax/macro/run_cmd/run_elab/addDecl,
#eval, set_option/leanOptions/export/attribute/instance/variable/include, private theorem/lemma,
let/have/suffices/open inside theorem signatures, and non-allowlisted or mid-file imports
(:888-917). More importantly the live path is the binding guard: 155 #print axioms lines must all
say "does not depend on any axioms" (:1006-1011), so even a Classic-adjacent proof the static
regex missed would fail.
Fail-closed static mode confirmed: U1-KG1 = run_live_lean and ... (:1190-1198);
overall_pass=bool(r...lean and all(...)) (:1542); --check --static-lean asserts
overall_pass is False and U1-KG1 is False (:1841-1842). Test :420-431 pins it.

================================================================================
V4 — U-2, P2 CLOSURES, LEAN PURITY, PARITY
================================================================================
Splits. 5 seeds persisted with 58/19/19 (artifact:4402-4935); seed 20261209 train has exactly 58
distinct ids, test 19, cal 19, union 96, no intersections (hand-counted). Every seed is re-fed to
verify_split_disjoint_exact at :1383-1389, which enforces pairwise disjointness, full partition,
and test-excluded centering (oracle:489-498).
U2-KG1: clean shuf R2 = -0.3775 <= 0.10 and 4 arms x 5 seeds (:1398-1401,1479-1482). PASS.
U2-KG2: kurtosis 1 - 8.5915618/151.0518223 = 0.9431218 and 1 - 0.0917457/0.5186642 = 0.8231116
on L11 (L8: 0.94370/0.82740); Procrustes delta 5.551115123125783e-17 <= 1e-6. PASS.
U2-KG3: C3 0.8435231/0.8941607 = 0.943369 and C4 0.8291886/0.8941607 = 0.927337, both >= 0.85,
both beat C2_rtn_3bit (0.19633 and 0.04917 vs -0.00104). PASS, and C4 trailing C5_randrot_3bit
(+0.11713) is stated honestly in report:68.
Lean purity/non-vacuity: I read all 1654 lines. It is a from-scratch constructive Int/RatQ
development; the substantive theorems have satisfiable hypotheses. sparse_mask_unbounded_refusal_
drift (:1072-1080) needs only an unmasked j with 0 < r j, produced by pigeonhole (:1012-1025);
cone8_bypass_sign_flip_witness (:1166-1171) evaluates to 4*1 + 8*(1-3) = -12, matching the
oracle's "-12" assertion; rat_dual_gram_cone_cert_witness (:1523-1530) uses the same 3/100,
1/40, 4/1, 3/2, 1/10, 3/20 as oracle:528-535, and 3/100 + 4*(1/40) = 13/100 <= 3/20 = 15/100.
had163_gram_check_true is a kernel `rfl` over all 256 dot products, not a tactic escape. I
recomputed had163Rows rows 0-8 against HAD163_MASKS bit patterns and all 9 match.
packages = [], toolchain pinned to leanprover/lean4:v4.36.0, lakefile keys whitelisted. 155
#print lines (VerifyAxioms.lean:2-156) == 155 theorems.
Parity: STAGE1_VERDICT.json (canonical, 13,300 B) and STAGE1_VERDICT_pretty.json (18,083 B) carry
identical sorted keys/values; report:31-39 table reproduces verdict:200-237 to the printed digit;
receipt:34 reproduces report:29/36. empirical payload 329a410f... and file 51d49284... agree
across artifact, verdict, receipt, manifest.

================================================================================
FINDINGS — P0 (none)
================================================================================
(none)

================================================================================
FINDINGS — P1 (none)
================================================================================
(none)

================================================================================
FINDINGS — P2 (9)
================================================================================
P2-1  V1 INFLATED_BY_LEAK branch drops the prereg's leak clause.
      verify_braid_sw_plato.py:1451-1453 labels INFLATED_BY_LEAK on
      "margin_raw >= +0.15 and R2 >= 0.15" only. PREREG:65 additionally requires
      leak inflation >= 0.15 R2 or "v10d fails SURVIVES while leaky passes". Repro: set
      margin_raw = 0.20, R2 = 0.39, leak inflation = 0.02 -> code says INFLATED_BY_LEAK,
      locked rule does not. Impact: latent misclassification; NOT triggered here
      (0.14399 < 0.15, so the borderline branch is taken and the literal label FALSIFIED
      is correct). Note also that PREREG:64-66 are non-exhaustive for margin in [0.15,0.25).

P2-2  Two of the three exact-Q certificate legs are tautologies.
      verify_braid_sw_plato.py:348 `q_kappa*q_spec <= q_b_drift` and :303
      `q_kappa*q_trace <= q_b_cert` can never fail on runner-shaped certs, because
      runner:1259/1266 build q_b_drift/q_b_cert with exact_q_product_ceil of exactly those
      factors. Concrete: 11573/10000 * 3245311/250000 = 15.0231936812 <= 15.023194
      (artifact:66-87) holds by the 3.2e-7 ceiling gap, by construction. So
      DRIFT_CERT_BOUND_INCONSISTENT (:348) and CERT_BOUND_INCONSISTENT (:303) only fire on
      the hand-built tuples in test:160-180, never on an artifact. Only the soundness and
      budget legs are substantive.

P2-3  The soundness leg does not discriminate; U1-KG4's discrimination is CAL-only.
      drift_sound_pass_rate = 1.0 (4/4) for B0, B1 AND B2 in both regimes (verdict:59,68,76,
      108,117,125), not just B3_*. Because spec >= drift_cal by construction and observed
      b_cert/drift_eval is 1.7-2.9x loose, the bound is satisfied for unprotected arms too.
      The pass/fail decision therefore reduces to b_cert <= 0.5*drift_cal(B0), i.e. almost
      exactly "B3's CAL drift <= ~50% of B0's" (runner:1196). The numbers are honest
      (drift_eval is held-out and is bounded), but the amendment's "drift-binding a-priori
      certificate" wording overstates the independence of the test.

P2-4  "B3_fp32" and every C*_fp32 arm execute in bf16, not fp32.
      runner:2035 loads dtype=torch.bfloat16; runner:1312 and :1917 write weights back as
      orig_weights[key].dtype (bf16). Drift/KL/AUROC for the fp32 arm are therefore
      round_bf16(W0+E), while the reported drift (runner:1240-1243) is computed analytically
      from the unrounded float64 E. Two representations of the same arm. Magnitude is small
      (~4e-3 relative at bf16 mantissa) but the label is imprecise, and the P2 disclosure
      list (amendment:64-65, report:54) covers only 2b/3b fake-quantization.

P2-5  Report prose hardcodes the current outcome.
      verify_braid_sw_plato.py:1762 prints "raw uncentered cos_raw margin {x:+.4f} < +0.15,
      missing by `0.0060`" unconditionally. The margin is derived, but "< +0.15" and the
      0.0060 delta are literals: had the margin been 0.16, or had the verdict been
      INFLATED_BY_LEAK/SURVIVES, the generated STAGE1_REPORT.md would still assert a false
      inequality and a stale 0.0060. Contradicts the renderer docstring at :1669
      ("0 hardcoded ... literals"); +0.25/+0.15 in :1738/1762/1763 are also literal rather
      than read from the prereg.

P2-6  Median-slack gate trusts an untied artifact float.
      verify_braid_sw_plato.py:1282 and :1311 append lrec["drift_cert_slack"] /
      ["dual_cert_slack"] and :1351-1352 gate on median <= 5.0. Those floats come straight
      from runner:1285/1293 and are never cross-tied to the exact-Q q_b_drift/q_drift_eval
      the same loop computes (unlike b_cert_drift_cal_only and drift_eval, which are tied).
      Low residual risk, but the "tight, non-trivial slack" claim rests partly on an
      unchecked artifact value.

P2-7  The persisted-split centering check is vacuous.
      verify_braid_sw_plato.py:1388 passes centering_ids=srec["train"], so oracle:498
      `s_ce.issubset(s_tr)` is train subset-of train. It certifies index disjointness only,
      not train-only centering; a runner that centered on test with these same persisted
      lists would still pass. (The runner code does center on train — runner:1550-1551 —
      but the verifier contributes no evidence for it, contrary to the P2-6 closure wording
      in amendment:72.)

P2-8  Fresh-synthetic parity is bit-exact and therefore BLAS-dependent.
      verify_braid_sw_plato.py:1151-1155 requires strict_json_eq of a freshly re-run
      run_u1_synthetic against the stored artifact, i.e. bit-identical float64 from a fresh
      LAPACK SVD. runner:33 only setdefaults OPENBLAS_NUM_THREADS=4, so a different BLAS,
      thread count or CPU will raise SYNTHETIC_PARITY_MISMATCH on identical code and seed.
      Reproducibility brittleness of --check, not a soundness defect.

P2-9  Receipt rounding disagrees with the generated report in the last digit.
      RECEIPT.md:34 states AUROC "+0.1320 vs attacked B0" and "+0.0070 vs clean base";
      derived: 0.72916667-0.59722222 = 0.13194 and 0.72916667-0.72222222 = 0.00694, which
      STAGE1_REPORT.md:54 prints as +0.1319 / +0.0069. Cosmetic cross-file parity blemish in
      an otherwise hand-consistent receipt.

================================================================================
READ-ONLY VERIFICATION BOUNDARIES
================================================================================
- No shell, no writes, no network: read_file only, per instruction.
- SHA-256 values were NOT recomputed. Every digest was checked only for agreement across
  SHA256SUMS, the amendment, STAGE1_VERDICT.json/_pretty.json, STAGE1_REPORT.md and RECEIPT.md,
  and for internal consistency (16 required paths == 16 manifest lines == hygiene
  files_checked=16 with py_files_checked=4). Byte-level identity of the locked V1 pair
  (f35aca2e.../dbb39fdb...) is asserted by the verifier's fail-closed check, not re-derived here.
- Live Lean was NOT executed: no lake build, no VerifyAxioms run, no leanchecker --fresh. The
  155/155 empty-axiom result and 2/2 RC=0 are taken from the artifact and from code review of
  the guard logic (:1001-1017); they are not independently reproduced.
- The runner, verifier and test suite were NOT executed, so the 17/17 tests, 3x -I -B bit
  exactness and 16/16 sha256sum -c are code-reviewed claims, not observed ones.
- empirical_results_pretty.json was sampled (L1-220, 3825-4424, 4740-4979); L221-3824,
  L4425-4739 and L4980-6117 were not read. The SmolLM2 B2/B3/B4 per-layer rows, the four
  per_seed leak-audit blocks and the u2b per-arm tables therefore rest on the verifier's own
  exact-Q tie checks and on the cross-file arithmetic I did verify (arm means, reductions,
  margins, retention ratios, dispersion ratios all reproduce to the printed digit).
- Residual trust boundary worth stating plainly: --check re-executes only the synthetic arm.
  The SmolLM2-360M numbers are authentic only to the extent the artifact is authentic; the
  verifier bounds that by payload_sha256 plus per-layer exact-Q tie checks, which is the
  strongest check possible without re-running the model.
````
