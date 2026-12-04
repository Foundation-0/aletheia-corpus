# Blinded External R2 Audit Report — `EXP-HIST0RIA-AB-FUSION` (`studies/hist0ria_ab_fusion/`)

- **Audit ID:** `EXP-HIST0RIA-AB-FUSION-R2-AUDIT`
- **Date (UTC):** `2026-12-04 06:41Z`
- **Target Study:** `$HOME/Projects/expedition/studies/hist0ria_ab_fusion/` (`17` files, `7,227` total lines, `16` entries in `SHA256SUMS` `sha256:967d5506abb9c8d5ca2e4f74cdb53151559a9eba1261873b9b0d64652f920725`; `STAGE1_VERDICT.json` `sha256:f8bf75c81a6e18257ae632bf64578e67312a6fa4570150a0003f5d216e3d62ab`, `payload_sha256:1969ceacdfdd2ea5c9fea2bb923cb53df26dea68147090f88ab7e8d423a2add0`; `STAGE1_REPORT.md` `sha256:5be363732c825038079e0eaf9e8210ded4090efacb51fca0d79905594289d304`; `verify_hist0ria_ab.py` `sha256:042b58dc7288d808519d911e1d0d33ba68ba0e2198504d2552fd370cfc66c20b`; `test_hist0ria_ab.py` `sha256:d49855be06edc718fc71134492478c6d44147e9e73fdf6d9c12ef259677342cc`)
- **Law-4 Novelty Tier:** **`N1`** (Phase-A `N0` historical reconstructions fused with Phase-B Pure-`Init` Lean `4.36.0` lifts and `SOP-22` exact-operator spectral duality)
- **Execution Envelope:** CPU / Pure-`Init` Lean `4.36.0` only (`0` GPU execution, `$0` cloud spend)
- **External Reviewer Provenance (`SOP-11` Cross-Architecture / `H4` ZERO Claude, `$0` Marginal Credits):**
  - **CLI / Model:** `qwen` / `qwen4-max` (flat-rate Tier-1 subscription, `$0` cloud credits, `0` Claude per `H4`)
  - **Command Receipt:**
    `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r2/src --prompt $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r2/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r2/qwen_r2.log --timeout 1200`
  - **Flags Enforced by Launcher:** `qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s -o stream-json` (`route=PASS`, `h4=PASS`)
  - **External Outcome:** `rc=0`, `elapsed=645.9s`, `turns=29`, `tool_calls=40`, `homing=ORBITING p_fail=0.21 score=+0.58 (0.3ms)`; `prompt_sha256: a6bad2a9e7c4d9561d6e1027e0391ef8cb8911644118116de7fcbfde4ee7e7f2` (`100%` blinded/neutral: zero model/vendor/tier/CLI/R1/prior-fix hints); `log_sha256: 053885d5d44d3984dddcd2aaaea3ef224bd799bf509f37f3ba505ef9fd441495` (`238,968` B); `verbatim_sha256: 35bfb96901ece1fe601868c89b0d80f9bf0c47415d8951c51b691c400783a020` (`57` lines, `7,806` B)
  - **Snapshot Hygiene (`SOP-11` / `K-06`):** Isolated `chmod -R a-w` read-only snapshot at `$HOME/.cache/aletheia-snaps/hist0ria_ab_audit/r2/src/` (`.lake`/`__pycache__` excluded), `SNAP_PARITY=PASS` (`diff -rq` vs source study), `SHA256SUMS` `16/16 OK`, temporary snapshot and parent directory deleted post-verdict.

---

## 1. Verdict

**`PASS`** — **`P0: 0 | P1: 0 | P2: 1`**

- **External Cross-Architecture Reviewer (`qwen` / `qwen4-max`):** **`VERDICT: PASS`** (**`P0=0 | P1=0 | P2=1`**)
- **Host Deterministic Gate Suite:** **`PASS`** (every host gate passed with zero warnings, zero leaks, zero survivors, and bit-identical parity; source directory `$HOME/Projects/expedition/studies/hist0ria_ab_fusion/` remains untouched, `.lake`-free, and `__pycache__`-free).
- **Finding Confirmation:** Independently confirmed `qwen4-max`'s sole `P2` finding at `lean/Hist0riaAB/BamanaWalshDuality.lean:24` (header contents list claims `and involution (W_64 (W_64 v) = 64 * v)`, whereas the Lean module defines `u64Transform` at `:957` and proves `u64_kronecker_parseval` at `:992–1005` without a Lean `u64` involution theorem; `STAGE1_REPORT.md` accurately lists only `U_64` Kronecker Parseval for Lean, and `u64_parseval_and_involution` in `STAGE1_VERDICT.json` is genuinely verified in Python by `compute_core3_bamana_walsh` at `verify_hist0ria_ab.py:777–782`). Zero `P0` and zero `P1` issues remain.

---

## 2. Deterministic Host Verification Receipts

All mutable Lean/mutation checks were executed on an isolated copy (`r2/host_work` and `r2/mutate_work`) so `$HOME/Projects/expedition/studies/hist0ria_ab_fusion/` was never modified.

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Cold Lean `4.36.0` Build** | Clean copy (`host_work/lean`): `lake build` | **`PASS`** (`RC_LAKE_BUILD=0`, `packages = []`) |
| **`VerifyAxioms -DwarningAsError`** | Clean copy (`host_work/lean`): `lake env lean -DwarningAsError=true VerifyAxioms.lean` | **`PASS`** (`RC_VERIFY_AXIOMS=0`, `0` warnings, **`131/131`** public theorems literal `[]` zero axioms) |
| **`leanchecker --fresh`** | Clean copy (`host_work/lean`): `lake env leanchecker --fresh Hist0riaAB` & `lake env leanchecker --fresh VerifyAxioms` | **`PASS`** (`RC_LC_HIST=0`, `RC_LC_VERIFY=0`) |
| **Live Verifier (`--check`) & `FullEnvAudit`** | Clean copy (`host_work`): `python3 -I -B verify_hist0ria_ab.py --check` | **`PASS`** (`RC_LIVE_VERIFY=0`, `status=PASS`, `overall_pass=True`, `6/6` kill gates `True`; `FullEnvAudit`: `675/675` constants = `505` public + `170` private, `659` literal `[]`, `16` `[propext]`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `bad_other`) |
| **Unit Tests & R5 Controls** | Clean copy (`host_work`): `python3 -I -B test_hist0ria_ab.py` & `python3 -I -B verify_hist0ria_ab.py --test` | **`PASS`** (`Ran 11 tests in 0.733s`, `OK`, `RC_UNITTEST=0`; `controls_run=20`, `controls_caught=20`) |
| **`3x -I` Parity (R4)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_hist0ria_ab.py --check`, `verify_hist0ria_ab.py --static-lean`, and `test_hist0ria_ab.py` | **`PASS`** (`LIVE_CHECK_3X_I_PARITY=PASS` bit-identical; `STATIC_3X_I_PARITY=PASS` bit-identical; `TEST_3X_I_PARITY=PASS` ignoring timing; `audit-check --scripts` also recorded `r4_scripts_checked=2, r4_scripts_passed=2`) |
| **Mutation Testing (`aletheia mutate`)** | Clean copy (`mutate_work`): `python3 -B -m aletheia mutate --work-root .../mutate_work --guards require --max-mutants 0 --workers 4 --test-cmd "python3 -I -B test_hist0ria_ab.py" .../verify_hist0ria_ab.py` | **`PASS`** (`status=PASS`, `passed=True`, `null_mutant=passed`, **`209 / 209` killed (`100.0%`)**, `survived=0`, `truncated=False`) |
| **Aletheia `audit-check`** | `python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/hist0ria_ab_fusion --lean-audit --allow-project-import Hist0riaAB --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`status=PASS`, `files_scanned=17`, `py_files_scanned=2`, `json_files_scanned=2`, `lean_files_checked=7`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`, `crlf_count=0`, `ancestor_permission_findings_count=0`, `path_findings_count=0`) |
| **Cryptographic Manifest & Clean Tree** | `sha256sum -c SHA256SUMS`; `diff -rq` vs RO snapshot; check `.lake`/`__pycache__` absence | **`PASS`** (`16/16 OK`, `SNAP_PARITY=PASS`, zero `.lake` / `__pycache__` artifacts in target study) |

*(Note: Running `audit-check --scripts ... --safety-scan` directly on `host_work` after live `lake build` exercises `r4_scripts_checked=2, r4_scripts_passed=2` while flagging `.lake/build` binary `.olean` files as `1 skipped, 6 undecodable` under `safety-scan`, confirming why the source study intentionally ships `.lake`-free and passes `audit-check` cleanly.)*

---

## 3. Verbatim External Reviewer Report (`qwen` / `qwen4-max`)

`sha256: 35bfb96901ece1fe601868c89b0d80f9bf0c47415d8951c51b691c400783a020` (`57` lines, `7,806` B):

````markdown
I have completed a full read-only audit: every one of the 17 files was read completely in ≤500-line slices, and I cross-checked the Lean proofs, the Python verifier/scanner/kill-gates/R5 controls, and the report/verdict/manifest parity. Below is the verdict.

---

## Audit Summary

**Scope executed:** All 5 Lean modules (131 public theorems), `Hist0riaAB.lean`, `VerifyAxioms.lean`, `lakefile.toml`/`lake-manifest.json`/`lean-toolchain`, `verify_hist0ria_ab.py` (2013 L), `test_hist0ria_ab.py` (851 L), and all 5 docs/manifest files. Only `read_file`/`grep_search`/`glob` were used; no edits, no shell.

**Headline result:** The formalization and verifier are sound and internally consistent. All 131 theorems are genuine, non-vacuous, constructive Pure-`Init` proofs; the scanner/kill-gates/R5 controls are dynamically derived and bypass-resistant; arithmetic is zero-float exact; counts/claims parity holds. One minor documentation overclaim was found (P2). No P0/P1.

**Key positive evidence:**
- Reflection engine is real, not tautological: `zEvalPoly_zNorm` soundness by structural induction (`IntRingNorm.lean:886`) and bridge `zpoly_eq_of_znorm_eq` (`:914`); all call sites discharge `zNorm e1 = zNorm e2` by kernel `rfl`. I independently re-derived the identities it proves (al-Ṭūsī `4a³−27x²(a−x)=(3x−2a)²(3x+a)`, Descartes `(n+1)(r+1)²=2n`, Seki/Aitken cancellation, `t*²−4t*+2=0`).
- Non-vacuity: satisfiable hypotheses confirmed for `nine_chapters_incircle_universal` (`NineChaptersQ2.lean:673`, witness 8,15,17), `tangent_sphere_strictly_below_silver_int` (`:918`, n=8,num=1,den=3), `seki_aitken_exact_elim_qfrac` (`PolygonAcceleration.lean:210`, e≠0,r≠1), `tusi_cubic_no_nonneg_root_when_disc_neg` (`:492`, a=0,c=1). Universal iff `rm14_iff_walsh_peak_16` (`BamanaWalshDuality.lean:860`) proved both directions over all `Bit4→Bool`.
- Hand-recomputed witnesses match: Liu Hui 4-step isqrt replay → 267,949,193,445 etc. (`HipparchusLaw2b.lean:257`); Shen Kuo `10000^43 ≤ 3^361 < 10000^44` (`:340`); six-count 103,049 (`:190`); Kirkman face vector sums to 103,049; k=13 crossover (`PolygonAcceleration.lean:408`).
- Scanner/verifier hardening: zero floats/`math.pi`/float-`/` (all `//`), zero bare `assert`, zero host paths; strict JSON (`parse_strict_json:224`); dynamic `compute_kill_gates:1826`; 20 exact-code R5 controls (`run_r5_controls:1630`, `_expect_guard:1620` requires exact code, not any exception); non-mocked live Lean (`verify_lean_suite:1545`); strict `FullEnvAudit` accounting (`validate_live_lean_outputs:1397`). Lexer defeats char-literal/raw/interp comment bypasses (tested).
- Config clean: `lake-manifest.json` `"packages":[]`, `lakefile.toml` only 2 `lean_lib` targets, toolchain `v4.36.0`; root import-only; `VerifyAxioms.lean` `#print axioms` covers exactly the 131.

---

## 1. Severity Rubric
- **P0 (Critical):** Soundness flaw, vacuous/broken proof, axiom/sorry/native_decide leak, false report/verdict claim, trivially bypassed kill gate/R5 control, or broken crypto/JSON integrity.
- **P1 (Major):** Material scanner/verifier bypass/gap, missing theorem/file/gate coverage, cross-artifact parity mismatch, unguarded exception/host leak, or untested critical-guard edge case.
- **P2 (Minor):** Non-critical hardening opportunity, minor documentation inaccuracy, or style/clarity defect without soundness impact.

## 2. Findings

**P0:** None.

**P1:** None.

**P2:**
- **[P2] Module header claims a U₆₄ involution theorem that is not formalized — `lean/Hist0riaAB/BamanaWalshDuality.lean:24`.**
  - *Mechanism:* The header contents list states item 4 provides "universal 64-point Parseval … **and involution (`W_64 (W_64 v) = 64 * v`)**". The module defines `u64Transform` (`:957`) but proves only `u64_kronecker_parseval` (`:992`); there is no `u64` involution theorem (grep for `u64`/`kronecker` returns only the Parseval theorem). By contrast the FWHT₁₆ involution *is* proved (`fwht16_involution_universal:704`), so the header conflates the two.
  - *Impact:* Purely a docstring overstatement; **no soundness impact**. The authoritative artifacts are correctly scoped: `STAGE1_REPORT.md` lists only "U₆₄ … Kronecker Parseval" for Lean, and the verdict key `u64_parseval_and_involution` is a **Python** result genuinely computed in `compute_core3_bamana_walsh` (`verify_hist0ria_ab.py:735`, which checks `u64_kronecker_wht(w64) == [64*x …]`). Fix: drop "and involution" from line 24 or add the (easy) Lean involution theorem.

**Verification-scope note (not a defect):** `FULL_ENV_AUDIT_SCRIPT` (`verify_hist0ria_ab.py:129`) emits only aggregate counts, so the report's name-level split "16 = 11 `.injEq` + 5 `instReprZExpr*`" is descriptive, not name-enforced. The count `≤16` and propext-only purity **are** enforced (`validate_live_lean_outputs:1397`), no `propext` token may appear in code (static scanner), and I independently corroborated **11** `.injEq` from the six inductive/structure declarations (ZExpr 6 constructors + QFrac + QS2 + Bit4 + Bit2 + Law2bRecord). The "5 `instReprZExpr*`" sub-count requires running Lean to enumerate generated names and is not provable from source alone.

## 3. Per-Artifact Verification Matrix

| Component | Thms/Checks | Soundness / Purity | Non-vacuity / Faithfulness | Coverage / Parity | Result |
|---|---|---|---|---|---|
| `IntRingNorm.lean` | 45 | Constructive; reflection sound (`:886`,`:914`); no forbidden tokens in code | Grothendieck `subPair` ring/order genuine; normalizer real | 45 in `VerifyAxioms` | PASS |
| `NineChaptersQ2.lean` | 43 | 2-adic descent, quotient-free `QFrac`/`QS2`, constructive trichotomy (`:545`) | `(8,15,17→6)`, universal incircle (`:673`), silver/tangent (`:918`) satisfiable | 43 covered | PASS |
| `PolygonAcceleration.lean` | 18 | Liu Hui/Seki/Kashi/al-Ṭūsī identities via reflection | k=13 crossover (`:408`), Seki `e≠0,r≠1` (`:210`), Tusi impossibility (`:492`) | 18 covered | PASS |
| `BamanaWalshDuality.lean` | 16 | Spectral duality iff (`:860`), Parseval (`:398`,`:737`), bent flat (`:910`) | `isAffine`/`walsh16`/`bent4` genuine; d_H∈{6,10} | 16 covered; **P2 header :24** | PASS (P2) |
| `HipparchusLaw2b.lean` | 9 | Six-count=103049 (`:190`), isqrt replay (`:257`), Shen Kuo bounds (`:340`), paired Law2b (`:375`) | Rescue/refusal/open records genuine, G2&G1 fail proved | 9 covered | PASS |
| `VerifyAxioms.lean` + `lake*` | 131 `#print` | Import-only root; `packages:[]`; 2 `lean_lib`, no exe/scripts; `v4.36.0` | — | printed_set == 131 public thms | PASS |
| `verify_hist0ria_ab.py` | KG1–6 + 20 R5 | Zero-float, strict JSON, dynamic gates (`:1826`), exact-code R5 (`:1630`), live Lean (`:1545`), FullEnvAudit (`:1397`) | Core1–4 exact `int`/`Fraction`/`isqrt` cross-checks match report | 131/16/20 constants (`:30–32`) | PASS |
| `test_hist0ria_ab.py` | unit/boundary/tamper | `unittest` (no bare assert); mocks only to isolate IO error | Covers lexer bypasses, all KG tampers, R5, JSON, live-output guards | Real-dir scan == 131 tested | PASS |
| Docs / Verdict / Manifest | counts & claims | No host paths/secrets; protocol/dossier consistent, no external mutation | Report accurate vs Lean & verdict | `SHA256SUMS` covers all 16 files; 45+43+18+16+9=131; 505+170=675; 659+16=675 | PASS |

**Read-only limitations (not re-executed here):** live Lean (`lake build`, `leanchecker --fresh`, `#print axioms`, `FullEnvAudit`), `aletheia mutate` (209/209), R4 `3x -I` parity, `aletheia audit-check`, and SHA-256 recomputation could not be run under the no-shell/read-only constraint. Their enforcing code is present and correct, and all reported values are internally consistent; the static proof audit found no soundness bypass.

## 4. Final Verdict

COUNTS: P0=0 | P1=0 | P2=1
VERDICT: PASS
````
