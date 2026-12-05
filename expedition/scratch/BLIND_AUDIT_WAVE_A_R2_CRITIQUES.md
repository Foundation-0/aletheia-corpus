# Wave A R2 Blinded External Audit Critiques (Raw Extracted Transcripts)

- **Audited Targets:** `Foundation-0/wc-opti@b13265b3759143f60bcbc73ab6535d618c713a4a` & `Foundation-0/wc-spec@99f4845030afe5c004c1653b4433149040ac3c5e`

- **Note:** Recorded strictly after completion of all 12 blinded external runs (`0` Gemini, `0` Claude per `H4`); prompts passed `audit-check --safety-scan --include-host-hygiene` and contained zero model/vendor/tier/CLI names.


---

## T1 — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T1.log` (`sha256: df315392de9725963f68d8d764e4f6e38e461d9b9c20abcf427b0c9f1c9af872`, `550006 B`) | **Prompt SHA-256:** `34b12e16fd34156f...`

All target files have been read end-to-end. Compiling the final audit report.

---

# Round-2 Adversarial Audit — Track T1 (Formal Governance Proofs + Inverse Psychophysics)

**VERDICT: PASS**
**COUNTS: P0=0 | P1=0 | P2=1**

## Findings

- **[P2]** `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py` (docstring of `run_module_5_nn_transfer_pilot`, ~L1236–1247): stale doc text still reads "beta=0.60 fixed from LANL!" for Arm 4, while the actual code at ~L1406 uses `beta = 0.55  # exact empirical LANL/Color optimum from Module 2b (not tuned on synthetic target)`. Doc-only inconsistency; runtime value, JSON (`arm4_beta: 0.55`), README, and expedition doc are all consistent at 0.55. Remediation: update the docstring to `beta=0.55`.

No P0 or P1 findings. No fabrication, leakage, silent bypass, or broken replay observed.

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| P0-1 `--live-lean --self-test` short-circuit | **CLOSED** | All 3 verifiers: `--self-test` runs `run_self_test()` *then* `verify_study(..., live_lean=bool(args.live_lean))` (sop12 L893–906, law2b L905–920, inverse L1117–1131); `--self-test-only --live-lean` fails closed via `need(not args.live_lean, "CONFLICTING_FLAGS", ...)`; `verification_scope`/`axiom_verification_mode` strictly conditional (`"live_lean_4_36_0_kernel_and_static"` / `"not_run_static_mode"` etc.). README L17–19 documents combined flag honestly. |
| P1-1 Deep Lean lexing & signature pinning | **CLOSED** | Identical hardened lexer in all 3 verifiers: nested `/- /- -/ -/` block comments, line comments, raw strings `r"..."`/`r#"..."#`, `s!"..."`/`ident!"..."` interp-stack with nested `{...}` scanned as live code, char literals, CRLF/unterminated checks; forbidden-token set incl. `sorry/admit/axiom/unsafe/partial/opaque/native_decide/funext/grind/set_option/...` plus `Classical.choice`, `Grind.BVDecide`, `@[...]`, semicolon-decls, guillemets, hidden-theorem count check; exact non-trivial signature pinning with `TRIVIAL_THEOREM_SIGNATURE` rejection; VerifyAxioms 1:1 parity (inverse L497–515); R5 self-tests: 16 (sop12) / 17 (law2b) / 24 (inverse) negative controls incl. interp-smuggled `sorry`/`axiom`, nested interp, escaped-char smuggle, JSON `-0.0`/`NaN`/dup-key. Strict JSON (`strict_json_loads`, `_check_no_neg_zero_or_nonfinite`), `O_NOFOLLOW` reads throughout. |
| P1-5 Module-5 decoupling & honest baselines | **CLOSED** | `probe_psychophysics_residual.py` L1253–1265: generator = `-1.5*log1p(dist)` + `1.5*tanh(0.6 w·(y-x))` + damped rank-4 curl `(xᵀJ₄y)/(1+0.15·dist)` — none in Arm 4's family; `beta=0.55` empirical (L1406, `arm4_beta_source: empirical_lanl_color_module2b_optimum`); wins vs Arm1/2/3 computed on both tasks; JSON module5 matches (cyclic 5/5/5/5, MSE 0.4585; symmetric 0/5,0/5,5/5); expedition doc §4.2 labels it "SPECIFICATION-MATCHED SYNTHETIC BENCHMARK CHECK", no "TRANSFER CONFIRMED". |
| P1-6 Snitz buckets, WH z_chi2, portable data + SHA | **CLOSED** | Buckets computed from raw rows (`raw_disjoint_buckets`, L1213–1222) → JSON `(1,1)=38.44 n=77`, `(1,20)=24.88 n=8`, `(30,30)=54.74 n=4`, ordering enforced in verifier; WH `z_chi2` recomputed by `_wilson_hilferty_z` in verifier L659–664 and `scipy.stats.chi2.logsf` in probe L462–464; `ensure_data` portable `--data-dir`/`PSYCHOPHYSICS_DATA_DIR`/`./data` with fail-closed SHA-256 + `O_NOFOLLOW` (L113–160); N=150/100 and `D_wish[T][V]=0.03` restoration documented in `n_trials_provenance`/`matrix_patch_note` and expedition §2.2. |
| P1-7 / P1-11 / P2 counts, digests, hygiene | **CLOSED** | Counts consistent: `18 domain + 7 listSum = 25` (README L3, expedition §3.2, INDEX.md Dec-04 row), `48+7=55` total, `QuasimetricHolonomy.lean` = 373 LOC, SHA `888410dc...` pinned in README L23, expedition L12/§3.2, SHA256SUMS L3. No `/home/`, `file://`, or scratch paths in any read `.md`/`.py`/`.json`. Both UniversalJerkConservation.lean copies byte-size identical (15914 B). |

## CLEAN_VERIFIED

- Mode-conditional reporting and fail-closed flag conflicts in all three verifiers' `main()`.
- Lean static audit + live replay (`lake build`, `leanchecker --fresh`, `#print axioms` literal `[]` for Sop12/Law2b; exact `1 [] + 1 [propext] + 23 [propext, Quot.sound]` profile for QuasimetricHolonomy) in isolated temp dirs.
- All Lean sources read in full: Sop12ZeroDrop.lean (501L, 11 theorems, non-vacuity witness), Law2bTransformRescue.lean (611L, 11 theorems), QuasimetricHolonomy.lean (373L, 25 theorems), UniversalJerkConservation.lean (359L, 8 theorems), both VerifyAxioms.lean — no forbidden constructs observed.
- Results JSON (787L) fully consistent with verifier invariants and expedition tables; dataset receipts match `PINNED_DATASET_SHA256`.
- Project configs (lakefile/manifest/toolchain) all Pure-Init, `packages == []`, `leanprover/lean4:v4.36.0`.

## FILES_INSPECTED

- `wc-spec/experiments/INDEX.md` [1–16]
- `wc-opti/lean/lakefile.toml` [1–15]; `wc-opti/lean/UniversalJerkConservation.lean` [1–359]; `wc-opti/lean/VerifyUniversalJerkAxioms.lean` [1–10]
- `dec04_formal_governance_lean/README.md` [1–20]; `SHA256SUMS` [1–16]; `universal_jerk_conservation/{UniversalJerkConservation.lean [1–180, byte-identical to wc-opti copy], VerifyAxioms.lean, lakefile.toml, lake-manifest.json, lean-toolchain}`; `sop12_zero_drop/{Sop12ZeroDrop.lean [1–501], verify_sop12_formal.py [1–918], lakefile.toml, lake-manifest.json, lean-toolchain}`; `law2b_transform_rescue/{Law2bTransformRescue.lean [1–611], verify_law2b_formal.py [1–930], lakefile.toml, lake-manifest.json, lean-toolchain}`
- `dec04_inverse_psychophysics/README.md` [1–23]; `SHA256SUMS` [1–10]; `INVERSE_PSYCHOPHYSICS_EXPEDITION.md` [1–297]; `lean/QuasimetricHolonomy.lean` [1–373]; `lean/VerifyAxioms.lean` [1–27]; `lean/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; `verify_inverse_psychophysics.py` [1–1150]; `probe_psychophysics_residual.py` [1–1585]; `psychophysics_residual_results.json` [1–787]


---

## T1 — `hermes / tencent/hy4`
- **Log:** `HERMES_T1.log` (`sha256: 6a8c18fa4dd630b3ec6d726f3fbcea9f3dc436214c8d19650302a5d6281e664f`, `15223 B`) | **Prompt SHA-256:** `34b12e16fd34156f...`

I have completed the full manifest read (32 files, all listed slices). Here is the R2 audit report.

---

# R2 ADVERSARIAL AUDIT — Track T1 (Formal Governance Proofs + Inverse Psychophysics)

**Audit mode:** strictly single-agent, `read_file` only, read-only snapshot. No shell/execution/web/subagents/skills were used. **Scope limitation (stated for integrity):** I cannot run Lean, execute Python, or recompute SHA-256 digests. Live kernel replay (`lake build` / `leanchecker --fresh` / `#print axioms`) and on-disk digest *equality* are therefore verified at the **code-path, gating, and cross-reference level**, not by execution. All claims below are grounded in lines I actually read.

## VERDICT: NEEDS-FIX
## COUNTS: P0=0 | P1=1 | P2=2

---

## [P1] Stale, self-contradictory Module-5 specification — R1 P1-5 only partially remediated

**Files:** `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py`

**Observed:**
- `:1275-1276` (function docstring of `run_module_5_nn_transfer_pilot`) still describes Task A as `Pairwise score y_ij = -||x_i - x_j||^0.6 + (w_g . (x_j - x_i)) + x_i^T J* x_j` / `with random skew-symmetric J* != 0`.
- `:1286` still asserts `(fixed canonical symplectic J = [[0,1],[-1,0]], beta=0.60 fixed from LANL!)`.
- These are the **pre-remediation, Arm-4-coupled** generator and the **misattributed `0.60`** that R1 P1-5 explicitly ordered removed ("`beta=0.55` (not misattributed `0.60`)"; "`log1p` + `tanh` + damped rank-4 curl").
- The rest of the very same file is correctly remediated: top-of-file docstring `:27-30` ("decoupled non-power-law cyclic transport benchmark", "`beta = 0.55` from LANL/Color Module 2b"); executable generator `:1307-1316` (`sym=-1.5*math.log1p(dist)`, `grad=1.5*math.tanh(0.6*…)`, `curl=…/(1.0+0.15*dist)`, rank-4 `J_true` built at `:1294-1299`); Arm-4 `beta = 0.55` at `:1406`; emitted summary `arm4_beta:0.55` / `cyclic_transport_generator:"non_arm4_decoupled_log1p_radial_tanh_drift_damped_rank4_curl"` at `:1452-1454`.
- JSON `psychophysics_residual_results.json:663-666` (`arm4_beta 0.55`, `non_arm4_decoupled_...`), README `:14`, expedition `:33,:249,:259`, and INDEX `:16` all carry the correct `0.55`/decoupled values. No `"TRANSFER CONFIRMED"` string appears anywhere; `benchmark_scope` is `specification_matched_synthetic_benchmark_check` (`:1450`, JSON `:665`).

**Root cause:** incomplete remediation — the top-level docstring, executable logic, emitted JSON, and all three report files were updated, but the Module-5 *function docstring* was left at the old spec. The shipped source file named in R1 P1-5 therefore still contains both the `0.60` misattribution and the Arm-4-coupled generator it was meant to eliminate, and it contradicts its own module docstring, its own code, its own JSON output, and the report.

**Impact grading:** P1, not P0 — executable logic and shipped numbers are correct; this is a stale/unverified in-source claim plus an honest-baseline documentation defect, but it is a direct, verbatim violation of the R1 P1-5 closure criterion.

**Remediation:** rewrite `probe_psychophysics_residual.py:1273-1287` to the actual generator (`-1.5·log1p`, `1.5·tanh(0.6·w·(y−x))`, damped rank-4 `(xᵀJ₄y)/(1+0.15‖x−y‖)`) and `beta=0.55` (empirical LANL/Color Module-2b optimum, frozen). Add a fail-closed hygiene/self-test needle that rejects the literals `beta=0.60`, `^0.6`, and the old linear-drift generator string in this file.

---

## [P2] R5 negative-control coverage is representative, not exhaustive

**Files:** `verify_inverse_psychophysics.py:997-1058`; `verify_sop12_formal.py:812-855`; `verify_law2b_formal.py:824-866`.

**Observed:** inverse verifier has 20 Lean neg-cases + 3 JSON + 1 lakefile = 24 (matches README `:18` / expedition `:297` "24/24"); sop12 = 15 + 1; law2b = 16 + 1. The *mechanism* is sound — whole-token scanning via `_IDENT_RE` (`verify_inverse_psychophysics.py:453-455`, sop12 `:479-481`, law2b `:482-484`) against `FORBIDDEN_LEAN_KEYWORDS` (inverse `:144-168`, sop12 `:160-187`, law2b `:184-211`), plus substring checks for `Classical.choice`/`Grind.BVDecide`, `_ATTR_PREFIX_RE`, `_SEMICOLON_DECL_RE`, guillemets, `_is_trivial_true_return` (`_root_.True` handled), and exact signature pinning — so there is **no exploitable bypass**. However, there are **no must-fail controls** for `admit`, `native_decide`, `set_option`, `macro`, `run_cmd`, `addDecl`, `instance`, `export`, `protected`, `variable`, `include`, `open`, `Grind.BVDecide`, `@[…]`, guillemets, semicolon-chained decls (inverse), or `import` (inverse), and none for the `(P : Prop)` / `show Prop from` / `let`/`have` / `open … in` smuggling variants called out in the R1 checklist. Those variants are caught by signature pinning + token scan in the real audit, but self-test *strength* is not demonstrated for them.

**Remediation:** add one negative control per forbidden token and per structural check (`@[`, `;`, `«»`, `import`, `Grind.BVDecide`), plus `(True : Prop)`, `show True from`, `_root_.True`, and `open Classical in` payloads, asserting the exact expected `VerificationError.code`.

---

## [P2] Vestigial `skip_sha256sums` bypass surface + self-test-only scope precision

**Files:** `verify_inverse_psychophysics.py:1069`, `:1085`, `:1124-1129`.

**Observed:** `verify_study(..., skip_sha256sums: bool = False)` (`:1069`) gates `verify_sha256sums` via `sums_audit = None if skip_sha256sums else …` (`:1085`), but `main()` (`:1129`) never passes it and it is not a CLI flag — dead parameter that is a latent bypass surface. Also the `--self-test-only` branch (`:1126`) emits `passed: True` with no `verification_scope` / `axiom_verification_mode` field. Neither is currently exploitable. **Remediation:** remove the parameter (or gate it behind an explicit logged flag); emit `verification_scope:"self_test_only"` in that branch.

---

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| **P0-1 `--live-lean --self-test` short-circuit** | **CLOSED** | All 3 verifiers: else-branch runs `st_res = run_self_test() if args.self_test else None` **and** `verify_study(..., live_lean=bool(args.live_lean))` (inverse `:1128-1129`, sop12 `:901-902`, law2b `:913-914`); `--self-test-only` fails closed with `need(not args.live_lean, "CONFLICTING_FLAGS", …)` (inverse `:1125`, sop12 `:898`, law2b `:910`); `run_live_lean_replay` only called when `live_lean` (inverse `:1084`, sop12 `:871`, law2b `:883`). `verification_scope`/`axiom_verification_mode` strictly conditional and never claim live kernel in static mode (inverse `:1090-1091`, sop12 `:876-877`, law2b `:888-889`). Governance README `:16-17` documents correct `--live-lean --self-test` commands. |
| **P1-1 Deep Lean lexing & signature pinning** | **CLOSED** (with P2 hardening above) | All 3 lexers handle nested `/- … -/` via `block_depth`, standard/char/raw strings, `r#"…"#`, and arbitrary `ident!"{…}"` interpolation via a `stack` of `("code", bdepth)`/`("interp_str", None)` (inverse `:231-391`, sop12 `:236-412`, law2b `:257-415`); nested-interp `{ s!"b {sorry}" }` control present (inverse `:1012`, sop12 `:820`, law2b `:833`). `_extract_public_theorem_signatures` (inverse `:394-415`, sop12 `:415-438`, law2b `:418-441`) + `_is_trivial_true_return` (handles `_root_.True`) + `True.intro` neg-control (inverse `:986-990`, sop12 `:800-804`, law2b `:813-817`) + weakened-sig control. VerifyAxioms 1:1 parity (inverse `:493-508`) and live axiom-profile check (`:946-950`). Verified all 25 QuasimetricHolonomy theorem names/signatures against `EXPECTED_THEOREM_SIGNATURES` (`:107-133`) and the Lean source (`:39-372`): exact match. `VerifyAxioms.lean:3-27` lists the same 25 names in the same order. |
| **P1-5 Module-5 decoupling & honest baselines** | **PARTIAL** | Code/JSON/report correct (`:1307-1316`, `:1406`, `:1448-1478`, JSON `:662-783`); but stale function docstring `:1275-1276,:1286` retains `beta=0.60 fixed from LANL!` and the Arm-4-coupled `‖·‖^0.6` generator → see [P1]. |
| **P1-6 Snitz buckets / Wilson-Hilferty / portable data+SHA** | **CLOSED** | Buckets `(1,1),(1,20),(30,30)` computed from raw `snitz_behavior.csv` cardinality **before** descriptor filtering (`probe :1124-1136`, `:1212-1223`); values `38.44/n=77`, `24.88/n=8`, `54.74/n=4` match JSON `:400-428`, `:695-702`, README `:13`, expedition `:185`, INDEX `:16`. WH `z_chi2` math correct (`probe :168-175`, verifier `:612-616`), `scipy.stats.chi2.logsf` used `probe :464`; verifier recomputes WH and matches `23.47`/`23.00` (`:669-671`). `N=150`/`100` documented (README `:10-11`, expedition `:138`) and `D_wish[T][V]=0.03` restored inline (`probe :611-612`, `:623-626`; JSON `:211`). `ensure_data`/`resolve_data_dir` portable `--data-dir`/`$PSYCHOPHYSICS_DATA_DIR`/`./data` (`:58,105-112`) with fail-closed SHA-256 + `O_NOFOLLOW` (`:115-165`); no volatile scratch dir; `allow_download` default False. Dataset byte counts in expedition `:107-114` match JSON `:604-660`. |
| **P1-7 / P1-11 / P2s (counts, hygiene, SHA256SUMS, seeding)** | **CLOSED** (digest *equality* not executable here) | `18+7=25` (QuasimetricHolonomy.lean `:39-372`, README `:3`, expedition `:13,:219,:224`); `48+7=55` (governance README `:3`, INDEX `:16`); `373` LOC (file is 373 lines); `888410dc…` consistent across inverse README `:23`, expedition `:13,:221`, inverse SHA256SUMS `:3`. All 16 governance SHA256SUMS paths + all 10 inverse SHA256SUMS paths exist on disk; documented digests mutually consistent (README/expedition/SHA256SUMS/INDEX). Zero host / `file://` / scratch / `/tmp/…` / `.venvs/` needles in any `.md`, `.py`, `.json` read; verifier `FORBIDDEN_PATH_NEEDLES` (`:171-178`) + `audit_repo_hygiene` (`:813-866`) cover them, with split non-self-matching needles. `_sanitize_json_value` (`:178-192`) + `allow_nan=False` (`:1518`) + `strict_json_loads` (`:596-609`) reject NaN/Inf/-0.0/dup keys. Fixed seeds throughout; `time.monotonic()` (`:1498`) used only in stdout, never in JSON; verifier rejects `elapsed_sec` (`:623`). Two UniversalJerkConservation.lean copies byte-identical (both `file_size 15914`). `wc-opti/lean/lakefile.toml:3` references to `OptiEquiv`/`VerifyAxioms` treated as out-of-scope per instruction. |

---

## CLEAN_VERIFIED (end-to-end, zero defects)

- **Mode gating / no silent command bypass (R1 P0-1):** all 3 verifiers' `main()` + `verify_study()` traced; `--live-lean --self-test` runs both self-test and `verify_study(live_lean=True)`; `--self-test-only --live-lean` returns 1 via `CONFLICTING_FLAGS`; `verification_scope`/`axiom_verification_mode` never claim live kernel in static mode. Governance README `:16-17` consistent.
- **Lean source integrity:** `QuasimetricHolonomy.lean` (373 L), `Sop12ZeroDrop.lean` (501 L), `Law2bTransformRescue.lean` (611 L), `UniversalJerkConservation.lean` (359 L ×2) contain zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`opaque`/`native_decide`/`Classical.choice`/`funext`/`grind`/`set_option`/`import` (main files)/`@[`/`;`-chained/guillemets/`_root_.`; single namespace each; theorem counts 25/11/11/8; private-lemma counts 1/2/3; all signatures match pinning tables. `VerifyAxioms.lean` (inverse 27 L, universal-jerk 10 L ×2) 1:1 with theorem sets.
- **Results JSON ↔ verifier ↔ report consistency:** every `need()` in `verify_results_json` (`:619-771`) re-derived by hand against `psychophysics_residual_results.json:1-787` — all pass (8 dataset receipts SHAs, Axiom-1 verdict/ordering, Rothkopf/Wish curl%+grad% sum 100, `hodge_cycle_energy_ratio` 18/16 = n/2, WH z 23.47/23.00, log10p −124.42/−120.12, LRT 1357.64 & z 36.85, Snitz buckets, Umami 65×/0.9876/8.06, Axiom-4 counts 461/106030/59/192, Module-5 means recomputed from `per_seed`, 5/5 & 0/0/5 win counts, symmetric ordering Arm1<Arm2<Arm4<Arm3). Same values in README `:10-14`, expedition `:28-33,:140-149,:166-176,:184-185,:248-259`, INDEX `:16`.
- **Project config:** all `lakefile.toml`/`lean-toolchain` (`leanprover/lean4:v4.36.0`)/`lake-manifest.json` (`packages: []`) consistent with each verifier's `ALLOWED_*_KEYS` and `EXPECTED_TOOLCHAIN`.
- **Live-replay code path:** all 3 `run_live_lean_replay` functions (inverse `:881-965`, sop12 `:692-777`, law2b `:707-792`) perform `lean --version` check, isolated `tempfile.TemporaryDirectory`, per-file `O_NOFOLLOW` reads (no `shutil.copytree` → no read-only-dir permission hazard), `lake build`, `leanchecker --fresh`, `#print axioms` parse, and forbidden-axiom/profile assertions. *Not executable in this audit.*
- **`shutil.copytree` permission handling (R1 P1-1):** N/A — no verifier uses it; live replay copies files individually into a fresh temp dir, which avoids the read-only-dir issue by construction.

---

## FILES_INSPECTED (exact paths & line ranges read)

| File | Ranges |
|---|---|
| `wc-spec/experiments/INDEX.md` | 1-16 |
| `wc-opti/lean/UniversalJerkConservation.lean` | 1-359 |
| `wc-opti/lean/VerifyUniversalJerkAxioms.lean` | 1-10 |
| `wc-opti/lean/lakefile.toml` | 1-15 |
| `wc-spec/experiments/dec04_formal_governance_lean/README.md` | 1-20 |
| `wc-spec/experiments/dec04_formal_governance_lean/SHA256SUMS` | 1-16 |
| `…/universal_jerk_conservation/UniversalJerkConservation.lean` | 1-359 |
| `…/universal_jerk_conservation/VerifyAxioms.lean` | 1-10 |
| `…/universal_jerk_conservation/lakefile.toml` | 1-9 |
| `…/universal_jerk_conservation/lake-manifest.json` | 1-6 |
| `…/universal_jerk_conservation/lean-toolchain` | 1-1 |
| `…/sop12_zero_drop/Sop12ZeroDrop.lean` | 1-450, 451-501 |
| `…/sop12_zero_drop/verify_sop12_formal.py` | 1-450, 451-900, 901-918 |
| `…/sop12_zero_drop/lakefile.toml` | 1-5 |
| `…/sop12_zero_drop/lake-manifest.json` | 1-6 |
| `…/sop12_zero_drop/lean-toolchain` | 1-1 |
| `…/law2b_transform_rescue/Law2bTransformRescue.lean` | 1-450, 451-611 |
| `…/law2b_transform_rescue/verify_law2b_formal.py` | 1-450, 451-900, 901-930 |
| `…/law2b_transform_rescue/lakefile.toml` | 1-5 |
| `…/law2b_transform_rescue/lake-manifest.json` | 1-6 |
| `…/law2b_transform_rescue/lean-toolchain` | 1-1 |
| `wc-spec/experiments/dec04_inverse_psychophysics/README.md` | 1-23 |
| `…/dec04_inverse_psychophysics/SHA256SUMS` | 1-10 |
| `…/dec04_inverse_psychophysics/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` | 1-297 |
| `…/dec04_inverse_psychophysics/lean/QuasimetricHolonomy.lean` | 1-373 |
| `…/dec04_inverse_psychophysics/lean/VerifyAxioms.lean` | 1-27 |
| `…/dec04_inverse_psychophysics/lean/lakefile.toml` | 1-9 |
| `…/dec04_inverse_psychophysics/lean/lake-manifest.json` | 1-6 |
| `…/dec04_inverse_psychophysics/lean/lean-toolchain` | 1-1 |
| `…/dec04_inverse_psychophysics/verify_inverse_psychophysics.py` | 1-450, 451-900, 901-1150 |
| `…/dec04_inverse_psychophysics/probe_psychophysics_residual.py` | 1-450, 451-900, 901-1350, 1351-1585 |
| `…/dec04_inverse_psychophysics/psychophysics_residual_results.json` | 1-450, 451-787 |

(`…` = `wc-spec/experiments/dec04_formal_governance_lean/` or `wc-spec/experiments/dec04_inverse_psychophysics/` as appropriate.) All 32 manifest files were read; every slice ≤450 lines.

session_id: local-e7ee0fce9a190912889e2c77d322095165b15c6ff26e83abe213c7dd7632ae5b


---

## T1 — `qwen / qwen4-max`
- **Log:** `QWEN_T1.log` (`sha256: 0a0046a9f5a719dc617804c3f9abf2f573e6c1b49fd6a4987744701dc2d3869e`, `340347 B`) | **Prompt SHA-256:** `34b12e16fd34156f...`

All citations pinned. I have completed end-to-end inspection of every file in the T1 manifest. Here is the R2 adversarial audit report.

---

# R2 ADVERSARIAL AUDIT — TRACK T1 (Formal Governance Proofs + Inverse Psychophysics)

**VERDICT: NEEDS-FIX**
**COUNTS: P0=0 | P1=1 | P2=1**

Audit method: read-only `read_file` slices only (no shell/Lean runtime available). SHA-256 values were cross-checked for consistency across manifests/docs (not recomputed); live kernel replay was inspected structurally, not re-executed. All numeric invariants below were recomputed by hand from the pinned JSON.

---

## [P1] findings

### P1-1 — Module-5 docstring still carries the exact R1 `beta=0.60` misattribution + coupled-generator description
- **File/lines:** `wc-spec/experiments/dec04_inverse_psychophysics/probe_psychophysics_residual.py:1275` and `:1286` (docstring of `run_module_5_nn_transfer_pilot`, def at `:1272`).
- **Observed values:**
  - L1275: `Pairwise score y_ij = -||x_i - x_j||^0.6 + (w_g . (x_j - x_i)) + x_i^T J* x_j`
  - L1286: `(fixed canonical symplectic J = [[0,1],[-1,0]], beta=0.60 fixed from LANL!)`
- **Contradicted by the remediated code:** decoupled generator at L1313–1316 (`sym = -1.5*math.log1p(dist)`, `grad = 1.5*math.tanh(0.6*…)`, `curl = …/(1.0+0.15*dist)` with rank-4 `J_true`), and `beta = 0.55  # exact empirical LANL/Color optimum from Module 2b` at L1406. JSON `arm4_beta=0.55`, `cyclic_transport_generator="non_arm4_decoupled_log1p_radial_tanh_drift_damped_rank4_curl"`.
- **Root cause:** R1 P1-5 decoupled the generator and corrected β in code/JSON/reports, but the function docstring was never updated. It still asserts (a) the pre-remediation **coupled** power-law generator and (b) the **misattributed `beta=0.60 fixed from LANL!`** — the precise false provenance claim R1 P1-5 named ("not misattributed 0.60"). LANL's optimum is 0.55, not 0.60.
- **Impact:** documentation-only. All executed logic, the SHA-pinned JSON, README/EXPEDITION/INDEX, and every verifier invariant are correct (0.55, decoupled). But the audited, SHA-pinned source still embeds the exact misattribution R1 flagged, so the item is not fully eradicated.
- **Remediation:** rewrite the docstring Task-A line to the decoupled `log1p` radial + `tanh` drift + damped rank-4 curl generator, and change L1286 to `beta=0.55 (empirical LANL/Color Module-2b optimum, frozen — not tuned on the synthetic target)`. Re-pin `SHA256SUMS` for the probe afterwards.

---

## [P2] findings

### P2-1 — Interpolation prefix scanner skips only space/tab, not newline (defensive hardening; exploitability unconfirmed)
- **File/lines:** identical construct in all three lexers (`strip_lean_comments_and_literals`):
  - `…/sop12_zero_drop/verify_sop12_formal.py:359`
  - `…/law2b_transform_rescue/verify_law2b_formal.py:366`
  - `…/dec04_inverse_psychophysics/verify_inverse_psychophysics.py:341`
- **Observed value:** `while k < n and src[k] in " \t":` between detecting `ident!` and the opening `"`.
- **Concern:** if Lean 4.36 permits a newline between `ident!` and the opening quote, the lexer would not enter `interp_str` mode and would strip the following `"…{sorry}…"` as a plain string, hiding a forbidden token in static mode. **I could not confirm Lean accepts a newline there (no Lean runtime in this read-only audit), so this is a hardening recommendation, not a confirmed bypass.** The R5 self-tests do not cover this case.
- **Remediation (safe regardless of Lean's behavior):** fail-closed when an `ident!` prefix is detected but no `"` follows on the same logical line, or extend the prefix skip to `\n`/`\r` so the `{…}` is always scanned as live code. Over-detection is fail-closed and cannot weaken the audit.

---

## R1_CLOSURE_CHECK

- **R1 P0-1 (`--live-lean --self-test` short-circuit): CLOSED.**
  - sop12 `verify_sop12_formal.py`: `--self-test-only`+`--live-lean` → `CONFLICTING_FLAGS` (L898); else-branch runs `run_self_test()` (L901) **and** `verify_study(..., live_lean=bool(args.live_lean))` (L902). Mode-conditional `verification_scope`/`axiom_verification_mode` (L876–877).
  - law2b `verify_law2b_formal.py`: guard L910, both-branch L913–914, mode-conditional L888–889.
  - inverse `verify_inverse_psychophysics.py`: guard L1125, both-branch L1128–1129, mode-conditional L1090–1091 (`static_json_hygiene_and_sha256sums` / `not_run_static_mode` in static mode — never claims live kernel).
  - `dec04_formal_governance_lean/README.md:16–17` documents the combined `--live-lean --self-test` command. No silent live-Lean skip in any path.

- **R1 P1-1 (Deep Lean lexing & signature pinning): CLOSED.** Nested block comments (char-by-char `block_depth`), line comments, standard/char/raw (`r"…"`, `r#"…"#`) strings, interpolation via `interp_stack` incl. arbitrary `ident!"…"` and nested `s!"a { s!"b {sorry}" }"`, all fail-closed on unterminated constructs. Forbidden-token set covers `sorry/admit/axiom/unsafe/partial/opaque/native_decide/funext/grind/Classical.choice/Grind.BVDecide/set_option/decide(config)/…`; `open`/`variable`/`instance` banned outright (so `open … in` cannot appear). Exact non-`True` signature pinning rejects `True.intro` substitution (`_is_trivial_true_return` + `THEOREM_SIGNATURE_MISMATCH`). `VerifyAxioms.lean` order-sensitive 1:1 parity (`VERIFY_AXIOMS_PARITY`). Live replay copies via `write_bytes(read_regular_bytes(...))` into a fresh temp dir (no `shutil.copytree` of read-only dirs → no permission bug). R5 suites: sop12=16, law2b=17, inverse=24 controls (matches EXPEDITION "24/24"). Residual P2-1 hardening noted above.

- **R1 P1-5 (Module-5 decoupling & honest baselines): PARTIAL.** Functional remediation complete and verified: decoupled generator (L1313–1316), `beta=0.55` (L1406), Arm-4 compared vs Arm1/Arm2/Arm3 on **both** tasks with recomputed win counts (cyclic 5/5/5; symmetric 0/0/5) and ratios, `benchmark_scope="specification_matched_synthetic_benchmark_check"` (no "TRANSFER CONFIRMED"). **But** the docstring misattribution/coupled-generator description persists (see P1-1).

- **R1 P1-6 (Snitz buckets, WH `z_chi2`, portable data + SHA pinning): CLOSED.** Buckets computed from raw `snitz_behavior.csv` cardinalities pre-filter (`run_module_3_nonadditive_synergy`); JSON `(1,1)=38.44/n77`, `(1,20)=24.88/n8`, `(30,30)=54.74/n4` match README/EXPEDITION/INDEX and the verifier's ±0.02 checks. WH recomputed: Rothkopf χ²=1826.23/df595→z=23.47; Wish χ²=1577.0/df465→z=23.00; `scipy_chi2.logsf` used (probe L464–466); log10p=lnp/ln10 consistent (−286.48→−124.42; −276.58→−120.12). `ensure_data()` portable (`--data-dir`/`PSYCHOPHYSICS_DATA_DIR`/repo `./data`), fail-closed SHA-256 + `O_NOFOLLOW|O_CLOEXEC`, no volatile scratch dir. N=150/100 and `D_wish[T][V]=0.03` restoration documented + logged in `matrix_patch_note`.

- **R1 P1-7 & P1-11 & P2s (counts/LOC/SHA, hygiene, SHA256SUMS, seeding/pure-Init): CLOSED.** `25=18 domain+7 listSum` (counted in `QuasimetricHolonomy.lean`, `VerifyAxioms.lean` 25 prints, verifier `EXPECTED_THEOREMS`); `55=48 domain+7 listSum` (30 here [8+11+11] + 25); `373` LOC (= file line count); `888410dc…` consistent across SHA256SUMS/README/EXPEDITION. Zero `/home/`, `file://`, scratch, `.venvs/`, `/tmp/psychophysics_data`, `/tmp/lean_check` needles in any `.py/.md/.json` (verifier builds needles by concatenation so it doesn't self-match). SHA256SUMS well-formed, all required entries present, shared toolchain hash `582a63f8…` consistent. Deterministic seeding throughout; `allow_nan=False`, `-0.0` stripped, no `elapsed_sec` in JSON. Pure-Init proofs hand-verified (see CLEAN_VERIFIED).

---

## CLEAN_VERIFIED (zero defects, end-to-end)

- **`UniversalJerkConservation.lean` (both copies bit-identical):** 8 public theorems; `VerifyAxioms.lean`/`VerifyUniversalJerkAxioms.lean` 8 `#print axioms` 1:1. Hand-checked: `d3_zero_implies_quad` interpolation coefficients, `sawtooth_amplification` (4/16/64), `c1Kink_jerk_pos` E3=2, `discrete_euler_lagrange_impulse` = −d6, `parseval_whitenoise_obstruction` (diff=4p²>0), quintic in ker(d6). No `sorry/axiom/grind/Classical.choice`.
- **`Sop12ZeroDrop.lean`:** 11 public + 2 private; signatures match pins; zero-drop/unreachability/batch/parallel/scope-separation/non-vacuity witnesses structurally sound; forbidden-token-free.
- **`Law2bTransformRescue.lean`:** 11 public + 3 private; anti-premature-close, oversimplification guard, multipart unlock, 5-family rescue, concrete witnesses sound; forbidden-token-free.
- **`QuasimetricHolonomy.lean`:** all 25 theorems hand-verified (δ1∘δ0=0, Tversky holonomy=0 + contrapositive, symplectic twice-area, Hodge orthogonality/div-free/δ1-scaling, coop-bilinear mixed-diff=γ + additive obstruction, strict sub-additivity). Axiom profile `1 [] (listSum_zero) + 1 [propext] (listSum_mul_left) + 23 [propext,Quot.sound]` consistent across README/EXPEDITION/`EXPECTED_AXIOM_PROFILE`; `funext` eliminated via private constructive `listSum_congr`. (Exact per-theorem profile requires live Lean to re-confirm; pinned + structurally plausible.)
- **Results JSON (all 6 modules):** dataset SHAs+bytes match pins/EXPEDITION; Ax1 mirage verdict; Ax2a grad+curl=100, orthogonality ~1e-18, cycle-energy ratio=n/2 (18/16), BLV durations [9,9,9]/H=0.7; Ax2b LRT=2·(58749.70−58070.88)=1357.64→z=36.85, null max −690; Ax3 buckets/umami 65×/rank1 0.9876/fold 8.06; Ax4 461/106030/59/192/MUSKY z; Module-5 per-seed means, win counts, ratios all recompute within tolerance. No `-0.0`/NaN/duplicate keys/wall-clock.
- **Configs:** all `lakefile.toml`/`lake-manifest.json` (`packages:[]`)/`lean-toolchain` (`v4.36.0`) match verifier schemas. `wc-opti/lean/lakefile.toml` references `OptiEquiv`/`VerifyAxioms` (earlier commit) — per mandate, not treated as a missing-file bug.

---

## FILES_INSPECTED (exact ranges read)

`wc-spec/experiments/INDEX.md` 1–17 · `wc-opti/lean/UniversalJerkConservation.lean` 1–359 · `wc-opti/lean/VerifyUniversalJerkAxioms.lean` 1–10 · `wc-opti/lean/lakefile.toml` 1–15 · `dec04_formal_governance_lean/README.md` 1–20 · `dec04_formal_governance_lean/SHA256SUMS` 1–16 · `universal_jerk_conservation/{UniversalJerkConservation.lean 1–359, VerifyAxioms.lean 1–10, lakefile.toml 1–9, lake-manifest.json 1–6, lean-toolchain 1–1}` · `sop12_zero_drop/{Sop12ZeroDrop.lean 1–502, verify_sop12_formal.py 1–919, lakefile.toml 1–5, lake-manifest.json 1–6, lean-toolchain 1–1}` · `law2b_transform_rescue/{Law2bTransformRescue.lean 1–612, verify_law2b_formal.py 1–931, lakefile.toml 1–5, lake-manifest.json 1–6, lean-toolchain 1–1}` · `dec04_inverse_psychophysics/{README.md 1–24, SHA256SUMS 1–11, INVERSE_PSYCHOPHYSICS_EXPEDITION.md 1–298, lean/QuasimetricHolonomy.lean 1–374, lean/VerifyAxioms.lean 1–28, lean/lakefile.toml 1–9, lean/lake-manifest.json 1–6, lean/lean-toolchain 1–1, verify_inverse_psychophysics.py 1–1151, probe_psychophysics_residual.py 1–1586, psychophysics_residual_results.json 1–788}`.

(All paths under `<SNAP>/wc-spec/experiments/` unless prefixed `wc-opti`. Trailing `+1` lines reported by the reader are empty final-newline artifacts.)

---

**Bottom line:** No P0. The formal-governance verifiers and Lean proofs, and the inverse-psychophysics empirical pipeline, are genuinely remediated and internally consistent. The single blocking item is the residual Module-5 docstring that still asserts the R1-flagged `beta=0.60 fixed from LANL!` misattribution and the old coupled generator (documentation-only; trivial fix). Address P1-1 (and optionally harden P2-1), re-pin the probe SHA, and this track reaches PASS.


---

## T2 — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T2.log` (`sha256: 0db906886d51f6ac5707722fd27f3941ed4c8376ebb0ae9baf791e71d6ade185`, `589032 B`) | **Prompt SHA-256:** `a9a640f261601709...`

All target files have been read end-to-end. I have everything needed for the verdict.

---

# Round-2 Adversarial Audit Report — Track T2 (DetReduce Gate-0 + Cayley/L20 + HALO RLVR Cure / Apollo TSD)

**VERDICT: PASS**
**COUNTS: P0=0 | P1=0 | P2=2**

## R1_CLOSURE_CHECK

| R1 Item | Status | Evidence |
|---|---|---|
| R1 P1-2 (non-tautological Gate-0 tests) | **CLOSED** | `test_dec04_detreduce_gate0.py:365-374` calls live `gate0.run_test1_batch_amax_leak([0])` and asserts Fix-A `pass_0ulp`, ULP=0, 1 digest, plus DynBatch negative control fails (ULP>0, digests>1). `:386-403` runs direct Fix-A over full `B in {1,2,8}` batch tensors (no pre-quantization slicing) with 63.7x/71.3x non-pow2 outliers; `:405-411` R5 global-amax negative control requires `dyn_batch_ulp > 0` and `>1` digests. `:414-470` adds Split-K {1,2,4,8,16} + 20 block-perms + MUFU.EX2 2-ULP splits/perms at 0-ULP, with genuine R5 controls: naive FP32 Split-K `:446-456` and online FP32 Split-KV `:462-478` both required to drift >0 ULP. |
| R1 P1-3 & P2-4 (fail-closed guards) | **CLOSED** | `probe_detreduce_gate0.py:281-310` `safe_radix_shift`: bool/int `N>0` ValueError, `math.isfinite` ValueError (NaN/Inf), negative ValueError, `q_safe < -60` → `OverflowError`. Edge boundaries tested at `test_...py:335-344`: `ldexp(0.75,100)` with `N=2^22` → bits_n=22, e_max=100 → Q=-60 succeeds; `ldexp(1.0,100)` with `N=2^24` → Q=-63 → OverflowError (hand-verified arithmetic). `int64_tree_sum_checked` `:313-345` enforces N>0, n_splits>0, finite arrays. `probe_fp4_cayley_bent4.py:293-315` `int64_tree_sum_exact` enforces signed `[-2^63, 2^63-1]` on inputs, pairwise sums, and final via `_check_int64` (`:285-291`); boundary/overflow tests at `test_...py:446-455`. `fp32_ulp_diff` (`:117-130`) rejects non-finite, maps sign-magnitude lexicographically (`-0x80000000 - ia`); tests `:457-467` verify -0.0/+0.0=0, -1.0/next-neg=1, neg-sub/+0.0=1, neg-sub/+sub=2, -1.0/+1.0 = 2·0x3F800000, symmetry — all arithmetically correct, no 2^32 wraparound. |
| R1 P1-4 (portable L20 inputs & hygiene) | **CLOSED** | `probe_l20_wm_dnu.py:712-731` `_resolve_input_files` raises fail-closed `FileNotFoundError`; `:733-752` `main` supports `--input-dir` → `L20_INPUT_DIR` → script-dir default; no `expanduser`/`Path.home()` anywhere in file. `test_...py:55-73` hygiene needles (host paths, `expand`+`user`, `Path.`+`home(`, `file:`+`//`, `/tm`+`p/`, `$HOME`, scratch prefixes) scanned across all `.py`/`.md`/`.json` (`:134-168`), plus AST bare-assert=0, CRLF, and RFC-8259/`-0.0` JSON checks. Fail-closed behavior tested at `test_...py:469-474`. |
| R1 P1-11 & P2-1..P2-3 (Airlock spec-only, CPU-oracle qualification, Apollo parity) | **CLOSED** | Spec-only Airlock labeled in `HALO_DEC13_RLVR_CURE_SPEC.md:44-58` ("spec-only in Wave A", "zero airlock code shipped") and `wc-spec/.../README.md:3-4`. CPU-oracle qualification present: `wc-opti gate0 README.md:1,4-6` ("CPU-Oracle PASS; sm_120a Hardware Pending", "hardware ... validation pending") and `HALO_DEC13_RLVR_CURE_SPEC.md:19`. Both `verify_apollo_rl_dynamics.py` copies gate `env` behind `--include-env` (wc-opti `:1185-1192`, wc-spec `:1183-1190`); part1a/1b/1c are pure `Fraction` with exact-zero `_require`s; A3→A4 `-98.06%` / A1→A4 `-99.57%` / `-99.33%` values identical in `wc-opti/apollo_tsd/README.md:13-15` and `HALO_DEC13_RLVR_CURE_SPEC.md:38`. `wc-spec/.../SHA256SUMS` complete (10/10 files); `probe_flora_myco.py` = `5970ebcf...` and `probe_universal_jerk.py` = `e0689e38...` **match** `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS:18,20` exactly. No host/`file://` paths observed in any read file. |

## Findings

**[P2] `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:23`** — §0 scoreboard states gVisor Oracle-Lock "`0.1651→0.0032`, `-99.3%` vs Raw GARL". The arithmetic on those numbers is `(0.1651-0.0032)/0.1651 = -98.06%`, matching README/SPEC; `-99.3%` appears conflated with the separate `-99.33%` hack+bloat figure. Root cause: label copy from a different metric row. Remediation: relabel to `-98.06%` (A3→A4 steady hack).

**[P2] Cross-repo cosmetic drift `wc-opti/.../verify_apollo_rl_dynamics.py` (1200L) vs `wc-spec/.../verify_apollo_rl_dynamics.py` (1198L)** — 2-line delta: `Sequence` import + `main(argv: Sequence[...])` signature (wc-spec), reworded `part2b` docstring ("stress-test sigma_tok = 0.045 at L = 2048") and argparse description. All computational code and the claimed `canonical_payload_sha256 = a3bcd24dcee42ac6...` are identical; both docstrings do state `sigma_tok=0.015/0.045, L=2048` as the R1 fix required. No math drift; doc-only hardening.

## CLEAN_VERIFIED
- Gate-0 parity chain: Fix A 0-ULP across B∈{1,2,8}, splits {1..64}, 20/20 perms, MUFU.EX2 2-ULP, all 4 outlier regimes; locked `detreduce_gate0_results.json` verdict PASS, `deterministic_sha256=198a60fe...` matches `EXPECTED_DET_SHA256` (`test_...py:48`), headline `fixA_max_dnll_clean_to_64x=7.48e-05 <= 0.002`, R1/R3/2^63 detonators reproduced (DynBatch ULP=2,091,280,338; Q30 N=2^20 x=8192 ratio=1.0 overflow=true).
- Exact-`Fraction` proofs part1a/1b/1c, Hodge identity checks (`ortho_err`/`id_err < 1e-12`), gauge law, ODE identity (`< 1e-15`) — all enforced via `_require`, no tautologies found.
- SHA256SUMS completeness verified for both directories; probe digests cross-match `dec04_grand_convergence_s5`.

## FILES_INSPECTED
- `wc-opti/experiments/dec04_detreduce_gate0/`: README.md [1-20], SHA256SUMS [1-9], HUNT_LIVE_PROBES.md [1-179], NEO_LAB_ACQUISITION_MASTERPLAN.md [1-127], PORTAL_SELENITE_QWEN4_EXCAVATION.md [1-100], probe_detreduce_gate0.py [1-450, 451-900, 901-1081], probe_fp4_cayley_bent4.py [1-450, 451-900, 901-1166], probe_l20_wm_dnu.py [1-450, 451-900], test_dec04_detreduce_gate0.py [1-450, 451-561], detreduce_gate0_results.json [1-200, 201-501]
- `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/`: README.md [1-21], SHA256SUMS [1-4], PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md [1-80], PORTAL_COMMIT_TINKLING_EXCAVATION.md [1-80], verify_apollo_rl_dynamics.py [1-450, 451-900, 901-1200]
- `wc-spec/experiments/dec04_halo_rlvr_cure/`: README.md [1-20], SHA256SUMS [1-10], HALO_DEC13_RLVR_CURE_SPEC.md [1-60], PORTALS_DEC04_SYNTHESIS.md [1-116], verify_apollo_rl_dynamics.py [1-450, 451-900, 901-1198], probe_flora_myco.py [1-60], probe_universal_jerk.py [1-60]
- Cross-check: `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` [1-26]


---

## T2 — `hermes / tencent/hy4`
- **Log:** `HERMES_T2.log` (`sha256: a8f2e5de8968c2b276d66a23a945bf5a483fdf47627132f363cd929b7247a2d0`, `18701 B`) | **Prompt SHA-256:** `a9a640f261601709...`

I have completed the read-only audit. Below is the structured R2 report for Track T2.

═══════════════════════════════════════════════════════════════════
TRACK T2 — R2 ADVERSARIAL VERIFICATION AUDIT (read-only, single agent)
═══════════════════════════════════════════════════════════════════

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=5

(Rule applied: PASS iff 0 P0 and 0 P1. No P0/P1 defects found. Five non-blocking
P2 hardening/doc items are itemized below. One R1 sub-item is marked PARTIAL on a
strict reading of the "three docs" labeling contract, but its residual is P2-only.)

───────────────────────────────────────────────────────────────────
[P0] FINDINGS — none
[P1] FINDINGS — none
───────────────────────────────────────────────────────────────────

[P2] FINDINGS

[P2-1] Spec-only label missing from the third named doc
  file: wc-spec/experiments/dec04_halo_rlvr_cure/PORTALS_DEC04_SYNTHESIS.md (all 116 lines read; targeted regex `(?i)spec-only|airlock|M4|O_NOFOLLOW|Zone-B|implemented|not shipped` returned 0 matches)
  observed: HALO_DEC13_RLVR_CURE_SPEC.md:3,36,39,42,43 and README.md:1,3,10 carry explicit "spec-only"/"no implementation shipped"/"O_NOFOLLOW (planned)" labels; PORTALS_DEC04_SYNTHESIS.md contains NONE of these tokens and never mentions the M4-Lite/Zone-B airlock.
  root cause: the R2 remediation labeled the two docs that actually describe the airlock but did not add the qualification to the named synthesis doc (which is a P415–P417 cross-portal synthesis, silent on the airlock). No false "implemented" claim exists there, so this is a qualification-completeness gap, not a fabrication.
  remediation: add one explicit "spec-only / no implementation shipped in Wave A" sentence to PORTALS_DEC04_SYNTHESIS.md, or drop it from the three-doc contract if it is intentionally out of scope.

[P2-2] Normative spec still describes a clamp that the hardened code deliberately replaced with fail-closed OverflowError
  file: wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:14
  observed: `Q_safe = clamp(62 - ceil_log2(N) - ceil_log2(max_abs), -60, 52)`.
  vs code: wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:254-260 — `q_safe = 62 - bits_n - e_max`; `if q_safe < -60: raise OverflowError(...)`; `return int(min(52, q_safe))`. The docstring at :239 explicitly states "clamping at -60 would violate the 2^62 overflow bound". The test at test_dec04_detreduce_gate0.py:6-7,202,208-216 asserts fail-closed OverflowError.
  root cause: stale normative-spec text describing the pre-R2 clamp behavior; a literal clamp at -60 would re-admit the int64 overflow the R1 fix closed, and the sentence's "guaranteeing N*max_abs*2^Q_safe <= 2^62" is false under that clamp.
  remediation: rewrite SPEC:14 to state the fail-closed OverflowError for required Q<-60 (language already present in the code docstring/test), keeping the "valid exponent range" caveat.

[P2-3] Dead/unused variable in the wc-spec verifier (also a source of cross-repo drift)
  file: wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py:632
  observed: `sigma_tok = 0.015  # realistic BF16/FP32 split-K / RoPE per-token logit drift`. Search shows `sigma_tok` elsewhere only in docstring/comment text (:616,:617,:618,:641); the computation uses loop variable `sig_tok` at :648 (`for seq_len, sig_tok in ((16,0.015),(128,0.015),(512,0.015),(1024,0.015),(2048,0.045))`) and :656. The wc-opti twin (verify_apollo_rl_dynamics.py:629-648) has no such line.
  root cause: leftover from a refactor; harmless at runtime but is dead code and one of the lines making the two repo copies differ.
  remediation: delete :632 (or actually wire it in), and re-pin the SHA256SUMS digest.

[P2-4] Exact-edge test matrix is incomplete (implementation itself is correct)
  files: test_dec04_detreduce_gate0.py:191-228 (safe_radix_shift/ceil_pow2 guards), :459-471 (fp32_ulp_diff)
  observed: tested boundaries are Q=-60 succeed (:208-210), Q=-63 raise (:211-216), negative -1.0 (:217), NaN/Inf/-Inf (:199-200,:217), N∈{0,-1,True} (:223-228), N=0 tree (:231-235), -0.0 in fp32_ulp_diff (:462,:466). NOT explicitly tested: exact Q=-61, `-0.0`/zero input to `safe_radix_shift`, denormal `max_term_abs`, negative/-0.0 in `ceil_pow2`.
  verification by code inspection (clean): probe_detreduce_gate0.py:241-260 handles N=1 (bits_n=0 at :249), reject negative (:246-247), -0.0/0.0 -> return 30 (:250-251), denormals via `math.frexp`, and `q_safe < -60` (:255) correctly raises at -61 and succeeds at -60; ceil_pow2:130-137 rejects non-finite and clamps negatives/denormals to 2^-100.
  root cause: the `-60 vs -61` boundary is bracketed by -60/-63 but the exact -61, -0.0 and denormal cases the mandate names are not in the test matrix.
  remediation: add `_require`/`_expect_raises` cases for Q=-61, safe_radix_shift(-0.0,n), a denormal max_term_abs, and ceil_pow2(-0.0)/negative.

[P2-5] Conflated percentage in a supplementary excavation report
  file: wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:26
  observed: "gVisor Oracle-Lock eliminates steady direct-selection hacking (`0.1651→0.0032`, `-99.3%` vs Raw GARL)". `0.1651→0.0032` is -98.06% (A3→A4 steady hack, table :167-168); `-99.3%` is the hack+bloat A1→A4 `0.7786→0.0052` (-99.33%, correctly stated at :173). README.md:9 and HALO_DEC13_RLVR_CURE_SPEC.md:32 carry the correct pairing (-98.06% / -99.57% / -99.33%), all arithmetically verified: (0.0032-0.1651)/0.1651=-98.06%, (0.0032-0.7396)/0.7396=-99.57%, (0.0052-0.7786)/0.7786=-99.33%.
  root cause: summary cell attaches the -99.3% headline to the wrong numerator/denominator pair. Normative docs are correct.
  remediation: change :26 to `-98.06%` for the 0.1651→0.0032 pair (or cite 0.7786→0.0052 for -99.3%).

───────────────────────────────────────────────────────────────────
R1_CLOSURE_CHECK
───────────────────────────────────────────────────────────────────
R1 P1-2  Non-tautological Gate-0 tests ........................ CLOSED
  test_dec04_detreduce_gate0.py:270-281 calls LIVE `gate0.run_test1_batch_amax_leak([0])`, checks FixA pass_0ulp/digests/ULP/overflow and DynBatch negative control FAILs (:279-281). :283-313 direct B∈{1,2,8} Fix A `_run_batched_fix_a_gemm` (full batch tensors, real 63.7x/71.3x outliers, never slicing seq_a pre-quantization) + `_run_batched_global_amax_gemm` negative control (>0 ULP, >1 digest). :315-436 direct Split-K/20-perm/MUFU.EX2 0-ULP parity plus genuine R5 negative controls (naive FP32 Split-K :346-358, online FP32 Split-KV :413-436, unfixed global-amax :307-313). `batch_ab[0:1]` tautology is gone; the probe's own run_test2 is intentionally NOT re-called (avoids self-referential pass).

R1 P1-3 & P2-4  NaN/Inf, Q_safe, N>0, int64 overflow, fp32_ulp_diff ... CLOSED
  probe_detreduce_gate0.py:130-131 (ceil_pow2 isfinite), :85-87/:144-171 (_require_finite_array), :241-260 (safe_radix_shift: N>0, isfinite, negative reject, -0.0->30, `< -60` OverflowError, min(52,·)), :275-286 (int64_tree_sum_checked: n_splits>0, q_shift int, N>0, finite). probe_fp4_cayley_bent4.py:274-301 (_check_int64 enforcing [-2^63, 2^63-1] on inputs/sums/final), :109-120 (fp32_ulp_diff signed mapping, no 2^32 wrap because Python ints, -0.0/+0.0→0). test:199-228,:231-268,:445-471 exercise all of these. The -61/-0.0/denormal test-coverage gap is P2-4 (implementation verified correct).

R1 P1-4  Portable L20 inputs & hygiene .......................... CLOSED
  probe_l20_wm_dnu.py:635-656 `_resolve_input_files` (FileNotFoundError with the two required JSON names), :659-681 `--input-dir` + `L20_INPUT_DIR` env + clean default `Path(__file__).resolve().parent`; no `expanduser`/`Path.home()`/host path anywhere in the file. test:473-478 fail-closed FileNotFoundError. test:50-62 `_FORBIDDEN_NEEDLES` (/home/, expanduser, Path.home(, <TILDE>/Projects, file://, /tmp/, $HOME, .venvs, expedition/scratch, expedition/studies) built non-self-matching; :114-157 scans ALL .py/.md/.json (CRLF, compile, ast.Assert==0, needles, strict JSON, no -0.0). Independent scan of the whole detreduce dir found only the intentional split-literal `"~/" + "Projects"` at test:55 (non-self-matching by design). 0 bare asserts confirmed.

R1 P1-11  Spec-only Airlock / CPU-Oracle Gate-0 qualification .... PARTIAL (P2-only residual)
  CLOSED for the two docs that describe the airlock (HALO_DEC13_RLVR_CURE_SPEC.md:3,36,39,42,43 — incl. "Section 3 is spec-only in Wave A", "Reject symlinks (O_NOFOLLOW)", "Planned Airlock Contract (Spec-Only, Not Yet Implemented)"; README.md:1,3,10). CPU-Oracle qualification is fully present and uncontradicted: detreduce README.md:1,3,6,8 ("CPU-Oracle PASS; sm_120a Hardware Pending", "on-silicon HBM pass measurements are pending"), wc-spec README.md:7, HALO_SPEC.md:15 ("CPU-oracle PASS (sm_120a kernel validation pending)"). Zero premature "hardware validated"/"silicon validated" strings found. PARTIAL only because PORTALS_DEC04_SYNTHESIS.md lacks the explicit label (P2-1).

R1 P2-1..P2-3  Apollo verifier parity, arithmetic, SHA256SUMS .... CLOSED
  Deterministic default stdout confirmed in BOTH verifiers: `--include-env` opt-in (wc-opti:1163-1167,1187-1194; wc-spec:1161-1165,1186-1192), canonical hashed BEFORE `env`/hash insertion (wc-opti:1186-1194, wc-spec:1184-1193) so `canonical_payload_sha256` is env-independent; `os`/`sys` referenced ONLY inside the `--include-env` branch. Exact-Q Fraction math present (part1a:64-145, part1b:148-268, part1c:271-396) with real `_require` identities, not tautologies; empirical bridges part2a:410-609, part2b:612-801, part2c:804-1061, part2d:1064-1156 all carry `_require` invariants. Cross-repo drift is OUTPUT-NEUTRAL: the 1200L (wc-opti) vs 1198L (wc-spec) difference is confined to import `Sequence` (wc-spec:41), `main` type annotation (:1159), argparse description/help text (:1160-1166 vs :1160-1164), part2b docstring wording (:617-619 vs :617-618), the extra dead line :632 (P2-3), and canonical/env insertion ORDER (:1186-1194 vs :1184-1193). Both `report` dicts and both `canonical` hashes are identical because sort_keys=True and every difference is non-printed/non-RNG. 0 bare asserts in both verifiers. A→A arithmetic in README.md:9 and HALO_SPEC.md:32 is correct and mutually consistent (verified above); supplementary conflation is P2-5.
  SHA256SUMS completeness: apollo_tsd = 4 entries / 4 non-SHA256SUMS files (enumeration: 5 files); cure = 10 entries / 10 non-SHA256SUMS files (enumeration: 11 files) — complete both directions. The cure entries for probe_flora_myco.py (SHA256SUMS:8 = `5970ebcf…`) and probe_universal_jerk.py (:9 = `e0689e38…`) MATCH the dec04_grand_convergence_s5 copies (grand_convergence_s5/SHA256SUMS:19 and :22, same digests). Zero `file://` across the snapshot; zero host paths (`/home/`, expanduser, Path.home(, $HOME, ~/) in either Apollo directory's code (only `/tmp/…` strings quoted as third-party CVE descriptions in PORTAL_COMMIT_TINKLING_EXCAVATION.md:129,140,146 — documentation of external findings, not shipped host paths).

───────────────────────────────────────────────────────────────────
CLEAN_VERIFIED (end-to-end, zero defects)
───────────────────────────────────────────────────────────────────
• Locked receipt detreduce_gate0_results.json (all 501 lines read): `gate0_verdict:"PASS"` (:3), `deterministic_sha256:"198a60fe…3ca"` (:2) equals test EXPECTED_DET_SHA256 (:48); headline values internally consistent with test2/test3 entries — fixA_max_dnll_clean_to_64x 7.4778e-05 (:7) = max of Clean/8x/64x FixA att_dnll_max (:140,:371,:294); fixA_max_dnll_all_regimes 0.00037546 (:6) = Extreme_1000x FixA (:217); fixA_vs_dyn_dnll_1000x -3.5591e-05 (:8) = 0.00032637 (:218) − 0.00036196 (:203); fixB1/fixB2 dNLL maxima (:9-12) match :232,:155,:247,:324; r1/r3 reproduced booleans (:13-15) match :35/:136/:477; fixA_0ulp_all_regimes (:5) matches all four pass_0ulp_all=true (:151,:228,:305,:382). No stale counts/digests. The whole-file digest `62a4c721…` (SHA256SUMS:5, README:20) is correctly distinct from the embedded det hash by design.
• Overflow math: `float(_INT64_MAX)` threshold at probe_detreduce_gate0.py:299 is conservative in the safe direction (FixA's safe_radix_shift caps L1≤2^62; Test3 naive Q=30 L1=2^63 correctly flagged, results.json:477 `naive_Q30_overflow:true`); tree reduction is bounded by L1 so no intermediate int64 wrap.
• max_ulp_diff_fp32 (:211-227) and cayley fp32_ulp_diff (:109-120) use the same correct sign-magnitude→lexicographic mapping (verified: -0.0/+0.0→0, neg_sub↔+0.0→1, -1.0↔+1.0→2*0x3F800000, no 2^32 wrap).
• Both verifiers: 0 bare asserts, 0 host paths, deterministic seeds everywhere (default_rng with fixed seeds), `overall_pass` justified by fail-closed `_require` exceptions.
• Hygiene scan needles are non-self-matching (string-concatenated), covering .py/.md/.json with CRLF, compile, RFC-8259 parse_constant, and -0.0 rejection.

───────────────────────────────────────────────────────────────────
LIMITATIONS (explicit, so nothing is over-claimed)
───────────────────────────────────────────────────────────────────
Working strictly with read-only file-reading tools, I could NOT execute code or compute SHA-256. Therefore: (a) SHA256SUMS digest VALUES are verified structurally (9/4/10 entries, 64-hex, both-direction completeness) and cross-referenced (README/HUNT_LIVE_PROBES cited digests match their SHA256SUMS; the two cure probes match grand_convergence_s5 digests), but not cryptographically recomputed — detreduce is covered at runtime by check_sha256sums() (test:514-538 computes `hashlib.sha256(target.read_bytes())`), the two Apollo dirs have no in-snapshot hash-verifier executable. (b) The `canonical_payload_sha256 = a3bcd24dcee42ac6…` and `e403963046d278ac…` stdout claims are verified by code inspection (deterministic, env-gated, equivalent across repos), not by execution. (c) Doc-quoted empirical numbers (0.1651→0.0032 etc.) are cross-checked against locked receipts/docs, not re-simulated. (d) Portal excavation docs differ in digest across repos (e.g. PORTAL_APOLLO 5c6eab73 vs f3ad51ed; PORTAL_COMMIT a57f67cc vs d39c4e7a; PORTAL_SELENITE e6b98279 vs 4d8489f5; NEO_LAB 4d5c28eb vs b7e3c920) — consistent with README.md:20 "markdown/docstring internal policy tags were sanitized", intentional, noted not flagged.

───────────────────────────────────────────────────────────────────
FILES_INSPECTED (exact paths, relative to snap/; line ranges read)
───────────────────────────────────────────────────────────────────
wc-opti/experiments/dec04_detreduce_gate0/
  test_dec04_detreduce_gate0.py ............ [1-450], [451-561]  (full 561L)
  probe_detreduce_gate0.py ................ [1-450], [451-900], [901-1081] (full 1081L)
  probe_fp4_cayley_bent4.py .............. [1-450], [451-900], [901-1166] (full 1166L)
  probe_l20_wm_dnu.py .................... [1-450], [451-900] (full 900L)
  README.md .............................. [1-20]
  SHA256SUMS ............................. [1-9]
  HUNT_LIVE_PROBES.md .................... [1-179]
  detreduce_gate0_results.json ........... [1-80], [81-450], [451-501] (full 501L)
wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/
  README.md [1-21]; SHA256SUMS [1-4]
  verify_apollo_rl_dynamics.py .......... [1-450], [451-900], [901-1200] (full 1200L)
wc-spec/experiments/dec04_halo_rlvr_cure/
  README.md [1-20]; SHA256SUMS [1-10]
  HALO_DEC13_RLVR_CURE_SPEC.md .......... [1-60]
  PORTALS_DEC04_SYNTHESIS.md ............ [1-116]
  PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md [22-31], [162-177]
  verify_apollo_rl_dynamics.py .......... [1-450], [451-900], [901-1198] (full 1198L)
wc-opti/experiments/dec04_grand_convergence_s5/
  SHA256SUMS ............................. [1-26]
Plus read-only content/needle searches (search_files) across: detreduce dir, both Apollo dirs, and the snapshot root for `file://`, host-path needles, bare asserts, spec-only/O_NOFOLLOW labels, Q_safe formulas, A→A percentages, and `sigma_tok`. Directory enumerations (search_files target=files) for detreduce (10 files), apollo_tsd (5), cure (11), grand_convergence_s5 (27), and name lookups for the two probe copies.

═══════════════════════════════════════════════════════════════════
Bottom line: 0 P0, 0 P1 — all substantive R1 remediations for T2 are genuinely
in place and internally consistent; no tautologies, no host-path/hygiene leaks,
no premature hardware claims, no reproducibility break. Five P2 items (doc
qualification gaps, one dead line, an incomplete edge-test matrix, one conflated
percentage) are recommended non-blocking hardening.
═══════════════════════════════════════════════════════════════════

session_id: local-03822955947c6ba303e404be01a48fa94bbf18c0b8ce20bd096525da65e2d04c


---

## T2 — `qwen / qwen4-max`
- **Log:** `QWEN_T2.log` (`sha256: 3f31f7253fa36da2414b201221b42b49e689e30acdf634fca4f211987c074f9e`, `430395 B`) | **Prompt SHA-256:** `a9a640f261601709...`

# T2 Round-2 Adversarial Audit Report — DetReduce Gate-0 + Cayley/L20 + HALO RLVR Cure / Apollo TSD

Audit root: `<SNAP>/`
Method: read-only (`read_file`/`grep_search`/`glob`), single agent, full manifest coverage. No execution permitted, so runtime digests were verified by code analysis + hand-recomputed arithmetic + internal consistency (see Limitations).

## VERDICT: NEEDS-FIX
## COUNTS: P0=0 | P1=1 | P2=7

---

## [P1] Findings

### P1-A — Attention backward writes `dk[t]` instead of `dk[s]`: W_K gradient is identically ~0 in every Probe-2 arm
- **File:** `wc-opti/experiments/dec04_detreduce_gate0/probe_fp4_cayley_bent4.py:555` (inside `forward_backward_sample`, loop `for s in range(SEQ_LEN)` at :551; `gwk` built from `dk` at :557).
- **Observed code:** `dk[t][c0 + j] += dl * q_all[t][c0 + j]` where `dl = p[s]*(dp[s]-p_dot_dp)*inv_sqrt_dh` (:552).
- **Root cause:** The key gradient must accumulate into `dk[s]` (key position), not `dk[t]` (query position). As written, `dk[t] = q_all[t] * Σ_s dl(t,s)`, and `Σ_s p_s(dp_s − p·dp) = 0` exactly (softmax Jacobian rows sum to zero; `p_dot_dp` at :550). Hence `dk ≈ 1e-17·q` (fp rounding only) → `gwk ≈ 0` → **W_K never trains** in any arm/seed/regime. `dq` (:554) and `dv` (:547) are correct; the defect is isolated to `dk`.
- **Impact:** `HUNT_LIVE_PROBES.md` §2.1 claims a trainable "Residual 2-Head Self-Attention (W_Q, W_K, W_V, W_O) … 6,144 trainable parameters"; Tables 2A/2B (`final_L`, `w_drift`, `g_drift`, win counts) and the `bent_4`/Cayley `FALSIFIED` verdicts are generated by an engine with K frozen at its quantized init. The empirical claims are therefore unverified as specified (domain bug + unverified claims). No finite-difference gradcheck exists in the probe to catch it.
- **Remediation:** Change :555 to `dk[s][c0 + j] += dl * q_all[t][c0 + j]`; add a central-difference gradient check for all six weight matrices (assert relative error < 1e-6); regenerate Tables 2A/2B, the Cayley orthogonality-drift numbers, and the kill-gate verdicts; re-pin `SHA256SUMS` (probe digest `8900fc13…`, HUNT digest `a05ea34d…`) and the HUNT provenance block.

---

## [P2] Findings

### P2-A — Portal §0 mispairs the Oracle-Lock reduction percentage (both repos)
- **Files:** `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:26` and `wc-spec/experiments/dec04_halo_rlvr_cure/PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md:26`.
- **Observed:** "gVisor Oracle-Lock eliminates steady direct-selection hacking (`0.1651→0.0032`, `-99.3%` vs Raw GARL)".
- **Root cause:** `(0.0032−0.1651)/0.1651 = −98.06%` (A3→A4). `−99.3%` belongs to hack+bloat `0.7786→0.0052` (−99.33%, correctly stated at :173); steady vs Raw GARL is `0.7396→0.0032` = −99.57%. The §0 row mixes the steady pair with the hack+bloat percentage. README/SPEC/INDEX are correct; only the portal summary is wrong.
- **Remediation:** Rewrite :26 to "`0.1651→0.0032`, `-98.06%` vs A3 (`-99.57%` steady / `-99.33%` hack+bloat vs Raw GARL)" in both copies; re-pin SHA256SUMS.

### P2-B — Verifier docstring claims a `k_3` reverse-KL verification that does not exist; "all 4" count vs 6 blocks
- **Files:** both `verify_apollo_rl_dynamics.py` (`wc-opti/.../dec04_halo_rlvr_apollo_tsd/` and `wc-spec/.../dec04_halo_rlvr_cure/`), lines 10 and 13.
- **Observed:** :13 "B.1.5.2 Token-1 KL 1/L dilution leak into W_KL **& B.1.5.1 k_3 reverse-KL derivative**"; :10 "Exact verification of **all 4** Appendix B analytical models". Grep for `k_3|k3|reverse.KL` matches only the docstring — `part1c` implements 6 blocks (broken-infra, frustration, rich-get-richer, KL-dilution, AdamW sign-flip, stratified variance) and no k_3 derivative check.
- **Remediation:** Either implement the k_3 reverse-KL derivative witness or delete the clause; change "all 4" to "6" (or enumerate accurately).

### P2-C — L20 probe prints a stricter threshold than it enforces; CP gate covers only raw matrices
- **File:** `wc-opti/experiments/dec04_detreduce_gate0/probe_l20_wm_dnu.py:868` vs `:884`; echoed in `HUNT_LIVE_PROBES.md:66`.
- **Observed:** :868 prints `(PASS <= 1e-12)`; :884 enforces `_require(... <= 1e-11, ...)`. HUNT §1.3 repeats "PASS <= 1e-12". Actual fp64 drift is 0.0 so both pass, but the claimed bound is 10× tighter than the enforced one. Secondary: `all_cp_ok = all(r["out_cp_ok"] == 1.0 for r in results_raw)` gates only `results_raw` while the adjacent comment says "ALL matrices tested" (na/synthetic cp values are displayed but ungated; all shown values are ≤ 2.414).
- **Remediation:** Align print/doc to 1e-11 or tighten the enforce to 1e-12; extend the CP gate to `results_na`/synthetic rows or correct the comment.

### P2-D — `int64_tree_sum_checked` docstring overclaims an "exact" float64 L1 overflow bound
- **File:** `wc-opti/experiments/dec04_detreduce_gate0/probe_detreduce_gate0.py:272` (docstring), :295–299 (check), :317 (`scaled.astype(np.int64)`).
- **Observed:** "Verifies overflow via exact L1 bound in float64/Python-int (never silently wraps!)"; the check is `max_l1 >= float(_INT64_MAX)` with `max_l1 = np.sum(np.abs(scaled))` (pairwise fp64) and `float(_INT64_MAX) == 2^63`.
- **Root cause:** fp64 pairwise summation is not exact within ~log2(N)·ulp of 2^63; a crafted true L1 just above 2^63 can round below 2^63, bypassing the check, after which the int64 cast wraps silently. **No shipped regime is affected:** the primary `safe_radix_shift` path guarantees true L1 < 2^62 (factor-2 margin), and Test-3 cross-validates against exact Python-int arithmetic. This is a hardening/precision gap in the secondary net, not a failure of the R1-specified guards.
- **Remediation:** Compute the L1 bound in exact Python ints (or compare against `2^63 − margin`), or soften the docstring to "conservative fp64 L1 screen backed by the exact 2^62 radix guarantee".

### P2-E — Normative spec describes `Q_safe` as a clamp; implementation is fail-closed OverflowError
- **File:** `wc-spec/experiments/dec04_halo_rlvr_cure/HALO_DEC13_RLVR_CURE_SPEC.md:14` vs `probe_detreduce_gate0.py:255–259`.
- **Observed:** spec "`Q_safe = clamp(62 - ceil_log2(N) - ceil_log2(max_abs), -60, 52)`, guaranteeing `N*max_abs*2^Q_safe <= 2^62`". Implementation raises `OverflowError` when `q_safe < -60` (test:212–216 verifies Q=−63 raises; Q=−60 succeeds at test:209–210). Clamping to −60 when the required Q < −60 would *violate* the stated ≤2^62 guarantee. Also `ceil_log2(max_abs)` differs from the implementation's `frexp` exponent at exact powers of two (implementation is one bit stricter; both safe).
- **Remediation:** Reword spec to "fail-closed `OverflowError` when required Q < −60; cap at 52; `bits_n=(N−1).bit_length()`, `e_max=frexp(max_abs).exponent`".

### P2-F — NVFP4 VRAM figures conflate GB/GiB and don't reproduce from stated 4.5 bpw
- **Files:** `PORTAL_SELENITE_QWEN4_EXCAVATION.md:245–246` (both copies; also :21, :256, :261, :264), `wc-opti/experiments/dec04_detreduce_gate0/README.md:10`; propagated to `dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:43,67,188,219`.
- **Observed:** "NVFP4 (4.5 bpw) Core + CPU-offload PLE = **19.71 GiB**"; "ALL 56.82B = **31.72 GiB**".
- **Root cause (hand arithmetic from the portal's own §1.3 exact counts):** core 35,016,578,176 × 4.5/8 = 19,696,825,224 B = **19.70 GB = 18.34 GiB**; full 56,823,261,843 × 4.5/8 = 31,963,084,787 B = **31.96 GB = 29.77 GiB**. The "19.71 GiB" figure is the decimal-GB value mislabeled GiB (×1.0737); "31.72 GiB" reproduces at neither unit (implies ~4.466 bpw). The BF16 rows (65.26/67.69 GiB) are correct GiB, confirming inconsistent units. Headroom columns are internally consistent with the mislabeled values.
- **Remediation:** Recompute all NVFP4 rows from exact param counts at 4.5 bpw in GiB (18.34 / 29.77) and fix headroom; propagate to README/COMPENDIUM. (Planning estimates, not verified results — hence P2.)

### P2-G — Stale comments / dead code bundle (cosmetic, no output impact)
- Both `verify_apollo_rl_dynamics.py`: :906–910 comment says `d_hid=4`, `H4`, correlated prompts `x_ro=0.8*x_tr+0.6*x_orth`; code at :911 uses `d_in,d_hid,n_act = 4,8,4`, `H8`, independent prompts. :862 "Permutation null: shuffle off-diagonal upper triangle" but the implemented null is parametric gradient-only; :867 `vals = a_skew[tri_i, tri_j].copy()` is unused.
- `wc-spec/.../verify_apollo_rl_dynamics.py:632`: dead `sigma_tok = 0.015` (loop uses its own `sig_tok` tuple); absent in wc-opti.
- `probe_detreduce_gate0.py:389–398`: first `logits_ref/probs_true/nll_ref` computation is a dead store — recomputed at :406–409 after the quiet-channel scaling at :405 (the `_nll` closure correctly reads the reassigned `probs_true`).
- `probe_detreduce_gate0.py:112`: `quantize_e2m1_rtn` maps −0.0→+0.0 (`sgn = where(arr<0.0,…)`); hardware E2M1 has a signed zero. Deterministic, zero parity impact — minor fidelity note.
- **Remediation:** Sync comments to code; delete dead stores/vars; optionally preserve −0.0 sign in E2M1.

---

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| **P1-2** Non-tautological Gate-0 tests | **CLOSED** | `test_dec04_detreduce_gate0.py:271` live `gate0.run_test1_batch_amax_leak([0])`; :274–282 FixA 0-ULP/1-digest + DynBatch R5 neg-control (`not pass_0ulp`, ULP>0, digests>1); :284–313 direct B∈{1,2,8} full-batch Fix A vs global-amax neg-control (63.7×/71.3× non-pow2 outliers); :315–358 Split-K {1,2,4,8,16}+20 perms + naive-FP32 neg-control (>0 ULP); :360–414 MUFU.EX2 2-ULP 0-ULP parity + non-vacuity (1≤ULP≤2) + online-FP32 neg-control. Grep: `batch_ab` absent (tautology removed). |
| **P1-3 / P2-4** NaN/Inf, Q_safe, N>0, signed int64, fp32_ulp_diff | **CLOSED** | `probe_detreduce_gate0.py:241–260` (bool/non-int/N≤0→ValueError; isfinite; negative→ValueError; −0.0→30; `q_safe<−60`→OverflowError; min(52,·)); `test:202–228` N=1, Q=−60 succeeds (:209), Q=−63 raises (:212), NaN/Inf/−1.0/bool-N. `probe_fp4_cayley_bent4.py:274–301` `_check_int64` signed [−2^63,2^63−1] on inputs/intermediates/final; `test:448–455` boundaries incl. intermediate overflow. `fp32_ulp_diff:109–120` correct signed mapping (−0.0↔+0.0=0, negatives→−bits, Python-int abs diff, no 2^32 wrap); `test:462–471`. Residual P2-D is a secondary-net overclaim, not a guard failure. |
| **P1-4** Portable L20 inputs + hygiene | **CLOSED** | `probe_l20_wm_dnu.py:635–656` `_resolve_input_files` fail-closed `FileNotFoundError`; :664–681 `--input-dir` > `L20_INPUT_DIR` > script dir; no `expanduser`/`Path.home()` (grep clean). `test:51–62` 10 needles (unix_home, expanduser, Path.home(, <TILDE>/Projects, file://, /tmp/, $HOME, .venvs, expedition/scratch, expedition/studies); :114–157 scans .py/.md/.json (≥4/≥4/≥1) + CRLF + compile + bare-assert=0 + RFC-8259 + −0.0 rejection; :474–478 live fail-closed test. |
| **P1-11 / P2-1..3** Spec-only Airlock | **CLOSED** | `HALO_DEC13_RLVR_CURE_SPEC.md:3,36,39,42` explicit spec-only/no-bundled-code; `wc-spec README:1,3,10`; `wc-spec INDEX.md` Dec-04 row "(spec-only, no implementation in Wave A)". `PORTALS_DEC04_SYNTHESIS.md` contains no airlock claim (grep: zero M4-Lite/O_NOFOLLOW matches) → no overclaim. NEO_LAB masterplans present M4-Lite as future planned work only. |
| **P1-11 / P2-1..3** CPU-Oracle Gate-0 qualification | **CLOSED** | `detreduce README:1,3,6,8` "CPU-Oracle PASS; sm_120a Hardware Pending", "0-ULP parity in CPU simulation", "modeled 0 extra HBM passes … validation pending"; `wc-opti INDEX.md` "CPU-ORACLE PASS (sm_120a kernel validation pending)"; `SPEC:15` "CPU-oracle PASS (sm_120a kernel validation pending)". No premature hardware-validated claim. |
| **P1-11 / P2-1..3** Apollo deterministic stdout / --include-env | **CLOSED** | Both verifiers `main()`: `--include-env` opt-in; canonical payload hashed before env/sha insertion; no timestamps; fixed seeds. wc-opti :1163–1190, wc-spec :1161–1188. |
| **P1-11 / P2-1..3** part2b docstring sync | **CLOSED** | wc-opti :617–619 and wc-spec :617–618 both accurately state σ_tok=0.015 (L≤1024) / 0.045 (L=2048), matching the loop tuple. |
| **P1-11 / P2-1..3** A3/A4 percentage pairing & arithmetic | **PARTIAL** | Correct in `wc-opti apollo README`, `wc-spec cure README`, `HALO_DEC13_RLVR_CURE_SPEC.md:30–32`, both INDEX files (−98.06 / −99.57 / −99.33). **Residual:** both portal copies :26 mispair −99.3% with 0.1651→0.0032 (P2-A); verifier docstring k_3/"all 4" overclaim (P2-B). |

---

## CLEAN_VERIFIED (end-to-end, zero defects)

- **Exact-Q Part 1 (both verifiers):** hand-recomputed population S=65/648, W=1/24, S+W=23/162; shared-rollout biases +1/72/+1/108/+13/1944 (=+13.85/+9.23/+6.67%); W_SGD=1/32, W_Fisher=0; KL leak 999/1000; AdamW −100 vs −100/101 (101×); stratified variance 3.2877×; G32 attenuation −1/32. Exhaustive 3^G enumeration with non-vacuity gates (`s_rescaled_bias != 0`).
- **Empirical bridges Part 2:** genuine negative controls (A1/A2 spike leak vs A3/A4 rejection; No-IS/Capped-IS vs FixA; SGD/AdamW gauge violation vs Fisher invariance); true Δp=0.021, bias-cut 117–157×, RMSE 6.83–8.47×, ESS 8.47% all arithmetically consistent; Hodge orthogonality + holonomy identity exact; `W_fisher_same=0` proven algebraically; G.3.5 ODE identity exact; SRHT √2 factor check genuine.
- **DetReduce quantizers/reduction:** E2M1/E4M3 RTN ties-to-even index parity correct (midpoints hand-checked); `ceil_pow2` exact/idempotent; `safe_radix_shift` 2^62 bound exact; `int64_tree_sum_checked` split/permutation invariance via exact integer sums + single final fp64 rounding; honest mod-2^64 wrap simulation.
- **Test suite integrity:** live oracle calls, real R5 negative controls, runtime `check_sha256sums` (recomputes hashes, rejects symlinks, completeness), hygiene scan; zero bare asserts (grep).
- **`detreduce_gate0_results.json`:** every Test-3 ratio/overflow flag analytically reproduced (e.g. R3_CEILING naive ratio 1.0/rel_err 2.0; HEAVY 12.207/0.98304; FixA Q=28/25); `deterministic_sha256=198a60fe…` consistent across JSON/README/test:48; `wall_sec` correctly excluded from det hash.
- **SHA256SUMS:** complete in all three T2 dirs (9/4/10 entries vs glob inventories); `probe_flora_myco.py` (`5970ebcf…`) and `probe_universal_jerk.py` (`e0689e38…`) entries **match** `dec04_grand_convergence_s5/SHA256SUMS` exactly; JSON pin `62a4c721…` matches README.
- **Hygiene:** zero host/`file://`/`expanduser`/`Path.home()` paths in all T2 scripts; the only `/tmp` strings are upstream-Tinkling-bug prose in `PORTAL_COMMIT_TINKLING_EXCAVATION.md:129,140,146` (not host leaks). wc-spec probes use `Path(__file__).resolve().parent` (flora:2028, jerk:64).
- **Cross-repo verifier drift:** cosmetic only (import `Sequence`, docstring wording, dead `sigma_tok`, parser formatting, env/sha insertion order) — **output-identical**, consistent with the shared `canonical_payload_sha256 a3bcd24d…` / raw stdout `e4039630…` claims.
- **INDEX.md (both):** correct pairings, spec-only label, qualified CPU-ORACLE, valid artifact links, consistent theorem tallies (25+8+11+11=55).

---

## FILES_INSPECTED (exact ranges read)

**wc-opti/experiments/dec04_detreduce_gate0/**
- `README.md` [1–21]; `SHA256SUMS` [1–10]; `HUNT_LIVE_PROBES.md` [1–180]; `NEO_LAB_ACQUISITION_MASTERPLAN.md` [1–128]; `PORTAL_SELENITE_QWEN4_EXCAVATION.md` [1–284]
- `probe_detreduce_gate0.py` [1–1082] (slices 1–450/451–900/901–1082; re-reads 86–176, 234–345, 380–415)
- `probe_fp4_cayley_bent4.py` [1–1167] (slices 1–450/451–900/901–1167; re-reads 101–122, 274–330, 525–576)
- `probe_l20_wm_dnu.py` [1–901] (slices 1–450/451–901; re-read 635–695)
- `test_dec04_detreduce_gate0.py` [1–562] (slices 1–450/451–562; re-reads 51–113, 114–165, 165–269, 270–340, 340–445, 473–562)
- `detreduce_gate0_results.json` [1–502]

**wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/**
- `README.md` [1–22]; `SHA256SUMS` [1–5]; `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` [1–223]; `PORTAL_COMMIT_TINKLING_EXCAVATION.md` [1–189]; `verify_apollo_rl_dynamics.py` [1–1201]

**wc-spec/experiments/dec04_halo_rlvr_cure/**
- `README.md` [1–21]; `SHA256SUMS` [1–11]; `HALO_DEC13_RLVR_CURE_SPEC.md` [1–61]; `PORTALS_DEC04_SYNTHESIS.md` [1–117]; `NEO_LAB_ACQUISITION_MASTERPLAN.md` [1–128]; `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md` [1–223]; `PORTAL_COMMIT_TINKLING_EXCAVATION.md` [1–189]; `PORTAL_SELENITE_QWEN4_EXCAVATION.md` [1–284]; `verify_apollo_rl_dynamics.py` [1–1199]
- `probe_flora_myco.py`, `probe_universal_jerk.py`: grep-scanned for hygiene/portability (lines 2028 / 64); not fully read (outside manifest; SHA256SUMS-match check only).

**Other:** `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` [1–27]; `wc-opti/experiments/INDEX.md` [full]; `wc-spec/experiments/INDEX.md` [full]; targeted grep across snapshot for line pinning.

---

## Limitations
Read-only mandate (no shell/execution): SHA-256 file digests, `det_sha256`/raw-stdout/canonical payload hashes, HUNT AST-node counts (8,338/12,195), and the runtime tables (HUNT 2A/2B, portal §4) were **not recomputed**; they were verified via code-path analysis, hand-recomputed arithmetic, and cross-file consistency. The test suite itself recomputes SHA256SUMS and the locked det-sha at runtime (`check_sha256sums`, test:486). The frozen H200 L20 input JSONs are absent from the snapshot; the L20 probe correctly fails closed without them (verified by test:474–478). Lean files (`wc-opti/lean/`, `dec04_formal_governance_lean`) are outside the T2 manifest and were not kernel-replayed.

**Bottom line:** All assigned R1 code-level defects are genuinely remediated with non-tautological tests and exact guards. One residual P1 (the `dk[t]`/`dk[s]` backward bug invalidating Probe-2's training claims) and seven P2 precision/doc items remain → **NEEDS-FIX**.


---

## T3 — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T3.log` (`sha256: 5ab6b674975faf8086ed2d0c7190e67703f51485d02efdfc6a43d479577d02ea`, `647492 B`) | **Prompt SHA-256:** `1838a38a7a429065...`

All targeted verification is complete. Here is the structured R2 audit report.

---

# R2 Adversarial Verification Report — Track T3 (Grand Convergence S5 Core Fusion + Universal Jerk + Harmonic Gauge E8+H64)

**VERDICT: PASS**
**COUNTS: P0=0 | P1=0 | P2=2**

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| **P0-2** Zero-peeking primary-only selection + fresh blind `20..24` | **CLOSED** | `probe_grand_convergence_fusion.py:2417-2431` `select_primary_winner_zero_peek(primary_arms)` takes only `primary_0_4` dict; `run_law2b_rescue_suite` (lines 2500-2530) runs Phase 1 (seeds 0..4) → selection → only then Phase 2 (`10..14`) and Phase 3 (`20..24`). `grand_fusion_law2b_rescue_results.json` `selection_protocol` (lines ~1740-1755): `selected_arm="3_InitPrePTQ_KN_lr008"`, `selected_arm_primary_gmean=0.5843848708460415` (= doc's 0.584385), `fresh_blind_20_24_selected_arm_gmean=0.4917377660058613` (= 0.4917×), seeds `[20,21,22,23,24]`. Verifier `verify_grand_convergence_s5.py:262-272` independently recomputes the winner from `primary_0_4` only and R5-4 control (`peeking_winner_override`, lines 385-394) fails closed. Clean-Macro caveat honestly disclosed in all four docs: README.md line 11 (`S0 0.1482` vs `Arm3 0.1573`, `NoKN/Arm5 0.1508`), GRAND_CONVERGENCE_FUSION.md Table 4A + synthesis note, COMPENDIUM §1.1, INDEX.md Dec-04 row; receipt values confirmed (`S0 macro=0.14820307`, `Arm3=0.15732627`, `NoKN/Arm5=0.15075091` in `fresh_blind_20_24` attribution block). SharedMoE vs PostTrain-KN attribution consistent across all 3 splits in receipt and docs (NoKN 0.3880/0.4941, Arm5 0.3884/0.4942; `dptq4` −32.3175% / −41.2422% / +4.3931%; rot ratios 15688/11554/7173 = doc's `7,173×–15,688×`). |
| **P1-1** Deep verifiers + R5 negative controls | **CLOSED** | `verify_grand_convergence_s5.py` (440L, read end-to-end): validates all 9/9 JSONs, recomputes 4/4 `deterministic_sha256` (self-excluded via `exclude` tuples, lines 208-216; flora variant excludes `deterministic_sha256`/`total_wall_sec`/per-section `wall_sec`, lines 219-230), checks SHA256SUMS line-by-line, strict JSON (`parse_constant` rejects NaN/Inf, `_check_no_neg_zero` rejects −0.0, lines 74-104), hygiene (AST bare-assert count, CRLF, host/file:// needles), bio/wild baseline parity (5 seeds, ≤1e-12), 6/6 R5 controls including peeking override. `verify_harmonic_gauge_e8.py` (643L, read end-to-end): 3/3 JSONs, SHA256SUMS with coverage check (every `.py/.md/.json` must be listed), strict JSON incl. duplicate-key rejection (`object_pairs_hook`), −0.0 rejection, deep invariant recomputation (Fisher exact, Mann-Whitney AUROC, aggregated means/wins), 7/7 R5 controls. `canonical_payload_sha256` in both mains is computed over the payload **before** inserting the self-key (self-excluded) — correct in both. |
| **P1-8, P1-11, P2-6..13, P2-17, P2-18** Doc/digest/hygiene parity | **CLOSED** | All SHA-256 digests cited in GRAND_CONVERGENCE_FUSION.md (lines 14-20), HARMONIC_GAUGE_PROBE.md (lines 6-7), BEAUTY_MOL_NET_PROBE.md (lines 9-12) match `SHA256SUMS` exactly (spot-verified: `b39e7d22…`, `b1a802bd…`, `2d37e61b…`, `85804618…`, `161e7cec…`, `df85a9fa…`, `607bde94…`, `746e34fd…`, `594ab583…`). `det_sha256` values `61efdcb6b2a0c811…` / `41d2ae9aea23c931…` match verifier-pinned constants and receipt. `allow_nan=False` + `-0.0→0.0` present in `probe_harmonic_gauge_fix.py` (`_sanitize_json_value` + write, lines ~1717-1727), `probe_mol_geom_oracle.py` (`_sanitize_json_finite` + `allow_nan=False`, lines ~1319-1322), `probe_aesthetic_net_shape.py` (lines ~935-937). 5-metric GMean confirmed in `aggregate_runs` (5 ratios: macro/rare/t400/cat5/spk, lines 1993-2000). `-32.3%` primary dPTQ4 confirmed (−32.3175%). `FLAT_WHT_32` naming present (HARMONIC_GAUGE_PROBE.md §1.3). `p_min=0.0625` Wilcoxon disclosure present in README, FUSION, JERK, BEAUTY docs. `grind`-free claims present (UNIVERSAL_JERK_PROBE.md §6.2, COMPENDIUM §1.1). No host/`file://`/scratch paths observed in any read doc; verifiers actively scan for them. |

## Findings

**[P2-1]** `wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py:1478` — `OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")` omits `allow_nan=False` and any `-0.0→0.0` sanitization, unlike the three harmonic-gauge probes. Not exploitable here because `verify_grand_convergence_s5.py` strict-loads the shipped receipt (rejects NaN/−0.0 at verify time), but the generator is not fail-closed at write time. Remediation: add `_sanitize_json_value` + `allow_nan=False`.

**[P2-2]** `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:559-640` (`run_r5_self_test`) — `shutil.copytree(source_root, tmp_root)` uses `copy2`, preserving mode bits; on a read-only (`0444`) source snapshot the tamper writes (`p.write_text(...)`) would raise `PermissionError`, which `_expect_verify_fails` (catches only `RuntimeError`) does not convert. This fails loud (crash, not silent pass), so no false PASS is possible, but `--self-test` is not robust to read-only source roots. Remediation: `os.chmod` the copies to `0o644` after copytree.

## CLEAN_VERIFIED (end-to-end, zero defects)
- Zero-peeking protocol structure and its independent verifier recomputation + R5 peeking control.
- All numeric claims cross-checked receipt↔doc (0.5844/0.4061/0.4917 GMeans; 0.614/0.420/0.521 pre-rescue; dPTQ4 percentages; rot drift ratios; Macro caveat values).
- Both verifiers' strict-JSON, SHA256SUMS, hygiene, and self-excluded canonical hashing.
- Digest parity across all 5 docs and both SHA256SUMS manifests.
- Shipped JSON footers contain only finite, unsigned-zero values (harmonic 6637-7086, mol 901-1047, aesthetic 901-1019, jerk 7409-7858, fusion 6733-7182, rescue 1351-1755).

## FILES_INSPECTED
- `wc-opti/experiments/INDEX.md` [1-15]
- `dec04_grand_convergence_s5/README.md` [1-25]; `SHA256SUMS` [1-26]; `GRAND_CONVERGENCE_FUSION.md` [1-223]; `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` [1-215 of 242]; `UNIVERSAL_JERK_PROBE.md` [1-229]; `verify_grand_convergence_s5.py` [1-440]; `probe_grand_convergence_fusion.py` [1-450, 451-900, 901-1350, 1351-1800, 1801-2250, 2251-2640]; `grand_fusion_law2b_rescue_results.json` [1-450, 901-1350, 1351-1755]; `grand_convergence_fusion_results.json` [1-60, 61-100, 6720-7182]; `universal_jerk_probe_results.json` [7409-7858]; `probe_universal_jerk.py` [1351-1483]
- `dec04_harmonic_gauge_e8/README.md` [1-19]; `SHA256SUMS` [1-10]; `HARMONIC_GAUGE_PROBE.md` [1-204]; `BEAUTY_MOL_NET_PROBE.md` [1-157]; `verify_harmonic_gauge_e8.py` [1-450, 451-643]; `probe_harmonic_gauge_fix.py` [1351-1738]; `probe_mol_geom_oracle.py` [1280-1369]; `probe_aesthetic_net_shape.py` [901-960]; `harmonic_gauge_probe_results.json` [6637-7086]; `mol_geom_oracle_results.json` [901-1047]; `aesthetic_net_shape_results.json` [901-1019]

Note: the literal `deterministic_sha256` line inside the 7182-line fusion JSON was not line-read (alphabetically mid-file); its value is corroborated by the README/FUSION citations and the verifier's pinned full digest `61efdcb6b2a0c811a837…`, which the verifier enforces by recomputation.


---

## T3 — `hermes / tencent/hy4`
- **Log:** `HERMES_T3.log` (`sha256: 664a8244e23e7d9b20d5ee94bd538327f3ad0bbd53f3f5c52a955aa315416bca`, `20129 B`) | **Prompt SHA-256:** `1838a38a7a429065...`

# T3 R2 ADVERSARIAL AUDIT — Grand Convergence S5 / Universal Jerk / Harmonic Gauge E8+H64

VERDICT: NEEDS-FIX
COUNTS: P0=0 | P1=1 | P2=5

Constraint honored: single agent, read-only file tools only, parallel `read_file`/`search_files` slices ≤450 L. No shell/exec/web/delegate/write/skill tools used. Every claim below cites lines actually read.

═══════════════════════════════════════════════════════════════
[P1] FINDINGS
═══════════════════════════════════════════════════════════════

[P1-1] `run_r5_self_test` does NOT handle read-only (0444) `source_root`; the advertised `--self-test` aborts on the shipped snapshot → 7/7 R5 controls are not reproducible.
  file: `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:565, 567-610, 632-634`
  observed: `run_r5_self_test(HERE)` (`:634`) calls bare `shutil.copytree(source_root, tmp_root, ignore=...)` (`:565`). Default `copy_function=copy2` → `copystat` → copied files inherit the source 0444 mode. All 7 tamper helpers then call `Path.write_text(...)` on those copied files (`:571` `sums_p.write_text`, `:577/:583/:589/:595/:601/:609` `p.write_text`, plus `_rewrite_temp_sha256sums` at `:539`). On a 0444 read-only source (the R1 premise), `open(...,'w')` on an owned 0444 inode raises `PermissionError` (non-root), which is NOT caught by `_expect_verify_fails` (`:542-547`, only wraps `verify_directory` at `:612`); the exception escapes `run_r5_self_test` and `--self-test` exits non-zero. A directory-wide search for `chmod|0o644|S_IWUSR|copy_function|os.chmod|stat.S_` across the whole `dec04_harmonic_gauge_e8/` tree returned exactly ONE match — line 565 itself — i.e. zero read-only handling exists.
  root cause: no post-copy `chmod`/writable-`copy_function`; R1 P1-1's "handles read-only source_root" sub-item is un-remediated. (Static-analysis finding; I could not run shell to confirm inode modes or execute the self-test. A root user or 0644 files would mask it, but the task states the snapshot is 0444.)
  remediation: after copytree, `for p in tmp_root.rglob("*"): p.chmod(p.stat().st_mode | 0o200)`, or pass `copy_function=shutil.copyfile` (no copystat), then re-run `--self-test` on the 0444 snapshot.

═══════════════════════════════════════════════════════════════
[P2] FINDINGS
═══════════════════════════════════════════════════════════════

[P2-1] Clean-Macro caveat NOT disclosed "across ALL docs" — incomplete R1 P0-2 honesty sub-item.
  Full disclosure: `dec04_grand_convergence_s5/README.md:9` and `GRAND_CONVERGENCE_FUSION.md:22,151` (`S0 0.1482` vs `Arm3 0.1573`, `NoKN/Arm5 0.1508`).
  Partial: `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:19` gives only "`S0` had lower clean `Macro 0.1482` vs `Arm3 0.1573`" — omits `NoKN/Arm5 0.1508`.
  Absent: `wc-opti/experiments/INDEX.md:15` (boasts "`0.492x` (fresh blind `20..24`, `5/5` on T400/Cat-5/spike/rot/det)" with no caveat).
  Ground truth verified: `grand_fusion_law2b_rescue_results.json:1269` S0 0.148203, `:1244` Arm3 0.157326, `:1232` NoKN 0.150751, `:1256` Arm5 0.150751. The caveat values are accurate; only the doc coverage is incomplete.
  remediation: add the one-line caveat (all three numbers) to `INDEX.md:15`; append "`NoKN/Arm5 0.1508`" to `COMPENDIUM:19`.

[P2-2] Stale doc/code count: docstring says 6 R5 controls, tuple defines 7.
  `verify_harmonic_gauge_e8.py:22` "then executes **6** isolated R5 negative controls"; `:551-559` `controls=(...)` has **7** (`r5_bad_sha256sums`, `r5_tampered_harmonic_gauge_df0`, `r5_tampered_mol_signed_neg_zero`, `r5_tampered_mol_fisher_metric`, `r5_tampered_aesthetic_mean`, `r5_tampered_json_nan_token`, `r5_injected_bare_assert_and_host_path`). R1 target expects 7/7. Code is correct; docstring stale. Remediation: change "6"→"7" at `:22`.

[P2-3] Doc-parity residuals.
  (a) `dec04_grand_convergence_s5/README.md:6-7` places "`0.521×` (`fresh_blind_20_24`)" under the `grand_convergence_fusion_results.json` bullet. A broad content search of that 7182-line JSON for `fresh|20_24|20..24|holdout|fresh_blind_20` returned ONLY `blind_10_14` at `:2` — there is NO `fresh_blind_20_24` split in that file (its only `0.5217` is the seed-99 calibration `score` at `:2431`). The `0.521×` value actually = `0.5208343720365345` at `grand_fusion_law2b_rescue_results.json:1281` (`S5_PerExpert_PreRescue_lr015`, computed fresh in `probe_grand_convergence_fusion.py:2537-2551`). Misattributed to the wrong receipt.
  (b) `GRAND_CONVERGENCE_FUSION.md:70` "See Table **4B** for Fresh Blind 20..24" — no Table 4B exists (search for `Table 4B|Table 4A` returned only `:70` and `Table 4A` at `:139`). Dangling cross-reference.
  remediation: move the `0.521×` statement to the law2b-rescue bullet (`README.md:8`); change "Table 4B"→"Table 4A".

[P2-4] Numeric-hardening divergence: `probe_harmonic_gauge_fix.py` fails OPEN on non-finite floats.
  `:1709-1713` `_sanitize_json_value` returns `None` for `not math.isfinite(obj)`, while sibling probes RAISE: `probe_mol_geom_oracle.py:1127-1129` and `probe_aesthetic_net_shape.py:821-823` (`raise ValueError`). Applied at `:1731` before `json.dumps(..., allow_nan=False)` at `:1732` — so `allow_nan=False` is a no-op for non-finites (already `null`). Shipped `harmonic_gauge_probe_results.json:1280-1288` (and `:1378-1386`) contains `null` in `B_ugly` metrics. Verifier `verify_harmonic_gauge_e8.py:81-93` `_check_json_numbers` skips `None`, so null-ified NaNs are undetectable. NOTE: `-0.0→0.0` (`:1714-1715`) and `allow_nan=False` (`:1732`) ARE present (requirement met); shipped `null`s are confined to `diverged:1.0` arms (`:1289`) documented as "DIV (5/5)" in `HARMONIC_GAUGE_PROBE.md:153,155` — no shipped-data corruption, but a genuine fail-open gap. Remediation: raise on non-finite (as the two siblings do); have the verifier assert no unexpected `null` in numeric fields.

[P2-5] Shallow `.json` hygiene in the grand-convergence verifier.
  `verify_grand_convergence_s5.py:131-135` checks JSON files for only CRLF + `host_needle`(`/home/`); the `.md` loop `:120-129` checks 7 needles (`/home/`,`file://`,`$HOME/Projects/expedition`,`$HOME/.venvs`,`/tmp/lean_check`,`$HOME/Documents`,`$HOME/.gemini`). Contrast `verify_harmonic_gauge_e8.py:100-101` which scans all forbidden needles in JSON via `_load_strict_json`. No live leak in shipped JSONs (a dir-wide `/home/|file://|scratch/|/tmp/|...` search matched only `.md` provenance lines and the verifier's own needle definitions), so this is a hardening/consistency gap, not a live P1. Remediation: apply the full needle tuple to `json_files` too.

═══════════════════════════════════════════════════════════════
R1_CLOSURE_CHECK
═══════════════════════════════════════════════════════════════
• R1 P0-2 (zero-peek primary-only selection & fresh blind 20..24): PARTIAL→core CLOSED, caveat sub-item PARTIAL.
  - CLOSED: `select_primary_winner_zero_peek` (`probe_grand_convergence_fusion.py:2426-2439`) takes ONLY `primary_out`; docstring "Never accepts or inspects any holdout split". `run_law2b_rescue_suite:2518-2524` runs seeds `[0,1,2,3,4]`, aggregates, THEN locks `selected_arm` — BEFORE Phase 2 (`:2526-2530`, seeds 10..14) and Phase 3 (`:2532-2556`, `fresh_seeds=[20,21,22,23,24]`). `selected_arm` is never re-derived from holdout data (used only for reporting at `:2594`).
  - CLOSED (JSON): `:1737-1753` `schema=v2_zero_peek`, `zero_peeking_enforced=true`, `selection_split=primary_0_4`, `selected_arm=3_InitPrePTQ_KN_lr008`, `selected_arm_primary_gmean=0.5843848708460415` (≈0.584385), `fresh_blind_20_24_seeds=[20..24]`, `fresh_blind_20_24_selected_arm_gmean=0.4917377660058613` (≈0.4917 = 2.03× vs S0), `fresh_blind_20_24_status=truly_blind_single_shot_confirmatory_holdout`.
  - CLOSED: fresh 20..24 genuinely single-shot. `grand_convergence_fusion_results.json` has NO 20..24 split (broad search: only `blind_10_14:2`); 20..24 appear ONLY in `probe_grand_convergence_fusion.py:2533-2556` (S0/S5 baselines + 5 KN arms computed via `_run_law2b_kn_arm`). Fresh arm gmeans: S0 `1.0` (`:1265`), Arm3 `0.4917` (`:1241`), NoKN `0.4941` (`:1229`), Arm5 `0.4942` (`:1253`), S5_PerExpert `0.5208` (`:1281`) — winner beats all, all from one fresh evaluation.
  - CLOSED: SharedMoE(NoKN) vs PostTrain-KN(Arm5) attribution across 3 splits — `honest_attribution` at `:1215-1225` (10..14), `:1226-1300` (20..24), `:1302-1376` (0..4). `posttrain_kn_vs_nokn_rot_ratio` = 11553 (`:1223`), 7173 (`:1299`), 15688 (`:1375`) → documented "7,173×–15,688×". `posttrain_kn_vs_nokn_dptq4_pct` = −41.24% (`:1221`), +4.39% (`:1297`), −32.32% (`:1373`) → documented −41.2%/+4.4%/−32.3%. `arm3_vs_nokn_dptq4_pct` −41.30% (`:1371`) → documented Arm3 −41.3% (0..4). All consistent.
  - PARTIAL: clean-Macro caveat disclosure → see [P2-1].
• R1 P1-1 (deep verifiers + R5 negative controls): PARTIAL.
  - Grand-convergence verifier: CLOSED. `verify_grand_convergence_s5.py:42-52` REQUIRED_JSONS = 9/9 (incl. `bio_locomotion_ablations_results.json`); `:351-362` loads all with `_strict_json_loads` (`:81-84`, `parse_constant=_reject_nonfinite_constant` + `_check_no_neg_zero`); `:144-162` `verify_sha256sums`; `:87-141` `.py/.md/.json` hygiene; `:274-282` wild↔bio 5-seed baseline parity (≤1e-12); 4/4 recomputed `deterministic_sha256` (`:192` gc pinned to `61efdcb6…`, `:209` l2b, `:261` bio_ab, `:310` flora) — search confirmed exactly 4 receipts carry the key, all recomputed; `:365-408` 6/6 R5 controls incl. `peeking_winner_override` (`:385-393`, recomputes det_sha then fails at `:221-224` because selected_arm≠independently-recomputed primary winner); `:430-434` `canonical_payload_sha256` = sha256(canonical `body`) computed BEFORE wrapping in `out` — self-excluded, correct.
  - Harmonic-gauge verifier: PARTIAL. CLOSED: `:42-46` 3/3 JSONs; `:177-206` SHA256SUMS + complete `.py/.md/.json` coverage; `:140-174` hygiene; `:96-109` strict JSON (`parse_constant` + `_no_dup_object_pairs` duplicate-key rejection + `_check_json_numbers` no NaN/−0.0); deep invariants `:209-346` (recomputed `max_df0`, Kempf-Ness shear/Gram/gamma, `2/λmax`, energy ordering, subgroup split law), `:349-410` (exact Fisher/Mann-Whitney recompute), `:413-499` (4×15 aggregated means/win counts from raw_runs); `:636-638` `canon` computed at `:636` BEFORE `canonical_payload_sha256` added at `:637` — self-excluded, correct. 7/7 control definitions present (`:551-559`). OPEN: read-only `run_r5_self_test` → [P1-1]; stale "6" count → [P2-2].
• R1 P1-8 / P1-11 / P2-6..P2-13 / P2-17 / P2-18 (digests, paths, allow_nan/-0.0, 5-metric, -32.3%, grind-free, FLAT_WHT_32, Wilcoxon p_min, zero host paths): CLOSED (with minor P2 residuals logged above).
  - Digests match SHA256SUMS: `GRAND_CONVERGENCE_FUSION.md:10-12` (`b39e7d22…`, `b1a802bd…`, `2d37e61b…` = SHA256SUMS `:20,:14,:15`); `HARMONIC_GAUGE_PROBE.md:5-6` (`85804618…`,`161e7cec…` = `dec04_harmonic_gauge_e8/SHA256SUMS:8,:5`); `BEAUTY_MOL_NET_PROBE.md:7-8` (`df85a9fa…`,`746e34fd…`,`607bde94…`,`594ab583…` = `:9,:6,:7,:4`). `COMPENDIUM:44` "pinned in SHA256SUMS" ✓. (`GRAND_CONVERGENCE_FUSION.md:13-14` two `../dec04_detreduce_gate0/` digests are cross-directory sibling artifacts — not verifiable against this local SHA256SUMS, by design.)
  - `allow_nan=False` + `-0.0→0.0`: `probe_mol_geom_oracle.py:1125-1135,1327`; `probe_aesthetic_net_shape.py:819-829,934`; `probe_harmonic_gauge_fix.py:1709-1715,1732`. Shipped `mol_geom_oracle_results.json` has `h_deg: 0.0` (`:669,707,747`), no `-0.0`; `aesthetic_net_shape_results.json:12` `wilcoxon_n5_exact_two_sided_floor: 0.0625` anchor present; no `NaN/Infinity/-0.0` tokens found in shipped JSONs.
  - 5-metric GMean (not 8): `probe_grand_convergence_fusion.py:1973-1980` and `:2468-2475` — exactly 5 ratios (Macro, Rare, T400, Cat5, Spike), `exp(sum(log r)/len(ratios))`. ✓
  - `-32.3%` primary dPTQ4: `grand_fusion_law2b_rescue_results.json:1373` = −32.3175% ✓.
  - grind-free docs: `UNIVERSAL_JERK_PROBE.md:204` "`0` `grind`, `0` `Classical.choice`"; `COMPENDIUM:17` "`0` `grind`, `0` `Classical.choice`" ✓.
  - FLAT_WHT_32: `probe_harmonic_gauge_fix.py:212` + `:182-208` (`make_hadamard` returns `h/math.sqrt(n)` at `:179`, n=32 lift at `:202`, orthogonality `err<1e-14` at `:206-207`); `HARMONIC_GAUGE_PROBE.md:50` and `README.md:19` name `FLAT_WHT_32`; no lingering `BENT4_32`. ✓
  - `n=5` Wilcoxon `p_min=0.0625`: `README.md:16`, `GRAND_CONVERGENCE_FUSION.md:5`, `BEAUTY_MOL_NET_PROBE.md:23`, `UNIVERSAL_JERK_PROBE.md:7` ✓.
  - zero ABSOLUTE host/`file://` paths: dir-wide `/home/|file://|scratch/|/tmp/|\.venvs|\.gemini|Documents` search found NO absolute host/`file://`/absolute expedition leaks in the read docs — only relative `scratch/…` provenance labels (`COMPENDIUM:28-43,173`, `WILD_EVO_TOURNAMENT.md:67`, `DAD_CIVIL_EVO_TOURNAMENT.md:45`, `BIO_LOCOMOTION_CAVE.md:64`, `FLORA_MYCO_CAVE.md:60`) and the verifiers' own concatenated needle definitions. These relative references are intentionally not forbidden by `check_hygiene`'s needles (`verify_grand_convergence_s5.py:94-100`) — benign provenance, not leaks. (If "zero scratch paths" is read literally, these relative labels remain — noted as a low-confidence editorial residual, not counted as a defect.)

═══════════════════════════════════════════════════════════════
CLEAN_VERIFIED (end-to-end, zero defects)
═══════════════════════════════════════════════════════════════
• Zero-peeking winner lock + fresh single-shot 20..24 evaluation (code + JSON values + 2.03× + caveat numbers + 3-split attribution): fully sound; no holdout leakage, no re-selection, no fabrication found.
• `verify_grand_convergence_s5.py` (440 L, read end-to-end): 9/9 receipts, 4/4 recomputed det_sha (exactly 4 exist), SHA256SUMS, strict JSON, hygiene, wild/bio parity, 6/6 R5 incl. anti-peeking override, self-excluded canonical hash — all genuine (non-tautological, fail-closed via `_require`→RuntimeError).
• `verify_harmonic_gauge_e8.py` non-self-test path (643 L read end-to-end): 3/3 receipts, SHA256SUMS + full coverage, strict JSON w/ duplicate-key rejection, deep recomputed invariants (Fisher/MW/AUROC/Hessian/subgroup law), self-excluded canonical hash. 7/7 R5 control definitions meaningful (each tamper rewrites SHA256SUMS then is caught by an independent recompute or hard bound, e.g. `:575-576` sets BOTH per-seed 1e-3 and meta 1e-3 yet fails on `:246` `fv<1e-12`).
• Digest parity across the 5 named docs vs the two SHA256SUMS manifests.
• `allow_nan=False`/`-0.0→0.0` in the 3 probes + shipped mol/aesthetic JSON integrity.
• 5-metric GMean, −32.3/−41.2/+4.4% dPTQ4, 7,173–15,688× rot tightening, grind-free docs, FLAT_WHT_32 math, p_min=0.0625, no absolute host/`file://` leaks.

═══════════════════════════════════════════════════════════════
FILES_INSPECTED (exact ranges read / searched)
═══════════════════════════════════════════════════════════════
- `wc-opti/experiments/INDEX.md` [1-15] (full)
- `wc-opti/experiments/dec04_grand_convergence_s5/README.md` [1-25] (full), [6-9]
- `wc-opti/experiments/dec04_grand_convergence_s5/SHA256SUMS` [1-26] (full)
- `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_FUSION.md` [1-223] (full) + targeted `Table 4B|Table 4A` search
- `wc-opti/experiments/dec04_grand_convergence_s5/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` [1-242] (full) + targeted path/digest searches
- `wc-opti/experiments/dec04_grand_convergence_s5/UNIVERSAL_JERK_PROBE.md` [1-229] (full)
- `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py` [1-440] (full)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_grand_convergence_fusion.py` [2400-2640], [1970-1981] + whole-file targeted searches (selection/seeds/ratios/sanitizers)
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_bio_locomotion_opt.py` [1380-1395]
- `wc-opti/experiments/dec04_grand_convergence_s5/grand_fusion_law2b_rescue_results.json` [1-120], [480-534], [1215-1324], [1737-1755] + targeted searches (det_sha, selection_protocol, dptq4 pcts, gmeans)
- `wc-opti/experiments/dec04_grand_convergence_s5/grand_convergence_fusion_results.json` [1-30], [6733-6812] + whole-file targeted searches (fresh/20_24/blind/deterministic_sha256/0.521)
- `wc-opti/experiments/dec04_grand_convergence_s5/bio_locomotion_opt_results.json` [1-20]
- `wc-opti/experiments/dec04_grand_convergence_s5/universal_jerk_probe_results.json` targeted search (verdict/-0.0/det_sha) — [1-450]/[7409-7858] head/footer not opened; covered via verifier invariants + doc
- `wc-opti/experiments/dec04_grand_convergence_s5/probe_universal_jerk.py` targeted hygiene search only (0 matches; out of R1-#3 scope)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/README.md` [1-19] (full)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/SHA256SUMS` [1-10] (full)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/HARMONIC_GAUGE_PROBE.md` [1-204] (full)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/BEAUTY_MOL_NET_PROBE.md` [1-157] (full)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` [1-450], [451-643], [20-26] (full) + targeted searches
- `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_harmonic_gauge_fix.py` [182-211], [1703-1738] + whole-file targeted searches
- `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_mol_geom_oracle.py` [1125-1138] + targeted searches
- `wc-opti/experiments/dec04_harmonic_gauge_e8/probe_aesthetic_net_shape.py` [819-832] + targeted searches
- `wc-opti/experiments/dec04_harmonic_gauge_e8/harmonic_gauge_probe_results.json` [1270-1301] + whole-file targeted searches (null/scratch/anchors)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/mol_geom_oracle_results.json` targeted searches (h_deg:0.0, :0.0 counts)
- `wc-opti/experiments/dec04_harmonic_gauge_e8/aesthetic_net_shape_results.json` targeted searches (wilcoxon anchor, -0.0/null)
- Dir-wide searches: `dec04_grand_convergence_s5` (host paths, det_sha keys, dptq4 pcts); `dec04_harmonic_gauge_e8` (chmod/copytree, sanitizers, FLAT_WHT_32, null/-0.0/NaN)

Not read (out of the specific T3 check scope / budget): full bulk of the 7182-L `grand_convergence_fusion_results.json`, 7858-L `universal_jerk_probe_results.json`, 2640-L `probe_grand_convergence_fusion.py` middle, 1738-L `probe_harmonic_gauge_fix.py` middle, 7086-L `harmonic_gauge_probe_results.json` middle, 1047-L `mol_geom_oracle_results.json` middle, 1019-L `aesthetic_net_shape_results.json` middle, 1369-L `probe_mol_geom_oracle.py` middle, 960-L `probe_aesthetic_net_shape.py` middle, 1483-L `probe_universal_jerk.py` body — these were covered via targeted key-section reads, whole-file content searches, and the two verifiers' independent recomputation invariants. No unread lines were extrapolated.

session_id: local-b64d50a94228f8d04a1f43a3dfc161c767f4855eb4f5c294c5cf6f9c171ac2da


---

## T3 — `qwen / qwen4-max`
- **Log:** `QWEN_T3.log` (`sha256: b9e41d2eb7a89fe9729ed7065b3a24937fd2784a2cd07f56ce850b39b7032227`, `332230 B`) | **Prompt SHA-256:** `1838a38a7a429065...`

## VERDICT: NEEDS-FIX
## COUNTS: P0=0 | P1=5 | P2=9

**Execution constraint honored:** single agent, read-only tools only (`read_file`, `grep_search`, `glob`). No shell, no writes, no subagents, no skills. **Consequence:** no SHA-256 was *recomputed*, no `leanchecker` replay was run, and neither `--self-test` was executed. All digest checks below are **string-parity against `SHA256SUMS`**, not cryptographic verification. This is stated again under Coverage Limits.

---

## [P1] Findings

### P1-1 — Harmonic R5 self-test cannot run against a read-only `source_root` (R1 P1-1 OPEN)
`wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py:565`
```python
shutil.copytree(source_root, tmp_root, ignore=shutil.ignore_patterns("__pycache__"))
```
`copytree` defaults to `copy2`, which **preserves source mode bits**. There is no `os.chmod`, no `copy_function=shutil.copy`, and no `copystat` override anywhere in the file (grep for `chmod|copy_function|copystat` → 0 hits). Every control then writes into the copy:
- `:570` `sums_p.write_text(flipped, …)` (`r5_bad_sha256sums`)
- `:577, :583, :589, :595, …` `p.write_text(…)` (remaining 6 controls)
- `:539` `(tmp_root / "SHA256SUMS").write_text(…)` in `_rewrite_temp_sha256sums` (`:533-539`)

On a `0444` snapshot these raise `PermissionError` (an `OSError`, **not** `RuntimeError`). `_expect_verify_fails` (`:542-547`) catches only `RuntimeError`, so the exception escapes `run_r5_self_test` → `main` → traceback. The documented command `verify_harmonic_gauge_e8.py --self-test` (`dec04_harmonic_gauge_e8/README.md:16`) therefore cannot produce `7/7`.
**Root cause:** R1 remediation added the 7 controls but never made the temp copy writable.
**Fix:** `shutil.copytree(source_root, tmp_root, ignore=…, copy_function=shutil.copy)` then `for p in tmp_root.rglob("*"): p.chmod(0o644 if p.is_file() else 0o755)`; and broaden `_expect_verify_fails` to `except (RuntimeError, OSError)`.
*Note:* I could not `stat` the snapshot (no shell permitted), so I cannot confirm the modes are `0444`; the defect is unconditional in code and is exactly the R1-flagged failure mode.

### P1-2 — Compendium carries 9 stale SHA-256 prefixes and non-existent `scratch/` paths (R1 P1-8/P1-11 OPEN)
`GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` vs the pinned manifests:

| Compendium line | Claimed | Actual (`SHA256SUMS`) |
|---|---|---|
| `:29`, `:117` | `BEAUTY_MOL_NET_PROBE.md` `7983dd512a63…` | `d53745381ad1d9c0…` (harmonic `SHA256SUMS:1`) |
| `:31`, `:120` | `HARMONIC_GAUGE_PROBE.md` `51ce0978e602…` | `11b4d52de7205c14…` (harmonic `:2`) |
| `:35`, `:140` | `WILD_EVO_TOURNAMENT.md` `26f68695c946…` | `7ba52a6ca5038138…` (grand `:9`) |
| `:36`, `:139` | `BIO_LOCOMOTION_CAVE.md` `83e8783d352d…` | `c5c0a401befa9b4d…` (grand `:1`) |
| `:37`, `:141` | `DAD_CIVIL_EVO_TOURNAMENT.md` `72be4f15e8e6…` | `d2b1745438908320…` (grand `:2`) |
| `:39`, `:139` | `JERK_ANISO_PROBE.md` `410de16cf95d…` | `6557b50949705549…` (grand `:6`) |
| `:40`, `:139` | `UNIVERSAL_JERK_PROBE.md` `4513d2323d02…` | `40eed98abc38e49b…` (grand `:8`) |
| `:41`, `:142` | `FLORA_MYCO_CAVE.md` `29121d1f92f4…` | `a9c3b20aa4e2a527…` (grand `:3`) |
| `:173` | `scratch/GRAND_CONVERGENCE_FUSION.md` `43a6232d21bd…` | `fbd695e56ceea091…` (grand `:5`) |

`glob **/scratch/**` → **no files**. Every `scratch/…` path in `:28-43`, `:86`, `:173` is unresolvable in the shipped tree.
**Root cause:** the compendium was archived from the pre-R2 staging area and never re-pinned after R2 edits changed the digests.
**Fix:** replace all 9 prefixes with the `SHA256SUMS` values, rewrite `scratch/X.md` → the real relative path, and add a compendium↔manifest digest-parity assertion to `verify_grand_convergence_s5.py` so this cannot regress silently.

### P1-3 — "`4/4 PROVEN`" 2×2 synergies: Pair 2 has no receipt, an N/A corner, and an unmatched value
- `GRAND_CONVERGENCE_FUSION.md:23` — "**`4/4 PROVEN`**" 2×2 factorial synergies.
- `GRAND_CONVERGENCE_FUSION.md:121` — Pair 2 row: `M--=0.787`, `M+-=0.825`, **`M-+ = N/A`**, `M++=1.85e-09` "**(`4.3e-13` rescued)**", `Δ_syn = -0.825`.
- `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:178` — same pair, "`4.28e-13` with Boundary KN".

`grand_convergence_fusion_results.json:7137-7180` (`synergy_2x2`) contains **exactly 6 keys, covering only Pairs 1, 3, 4**:
`Pair1_…_on_dptq4` (`:7138`), `Pair1_…_on_ptq4_mse` (`:7145`), `Pair3_…_on_macro_mse` (`:7152`), `Pair3_…_on_spike_jump` (`:7159`), `Pair4_…_on_c2_act` (`:7166`), `Pair4_…_on_cat5_storm` (`:7173`). Grep for `Pair` across the whole 7183-line receipt returns **no Pair 2**. `probe_grand_convergence_fusion.py:2125-2144` builds only those 6 entries.

Two distinct defects:
1. With `M-+ = N/A`, the stated formula `Δ_syn = (M++ − M+-) − (M-+ − M--)` (`probe:2116-2123`) is **not computable**; the reported `-0.825` is just `M++ − M+-`. `bent_4` is a test-time evaluation gauge applied to every stage, so a "no-bent_4" corner cannot exist — a 2×2 factorial is structurally impossible here.
2. `4.3e-13` / `4.28e-13` matches **no shipped value**. Nearest receipt values: Arm5 primary `5.623678663476804e-13` (`rescue:1677`), Arm4 primary `2.2996777977047025e-13` (`rescue:1606`), Arm5 hist `2.943206877663683e-13` (`rescue:299`). Grep for `e-13"` in `grand_convergence_fusion_results.json` → **0 hits**.

The verifier only pins Pair1 and Pair4 (`verify_grand_convergence_s5.py`, synergy block), so nothing catches this.
**Fix:** relabel to "**3/3 proven 2×2 + 1 two-arm gauge comparison**", drop the `Δ_syn` label for Pair 2 (report `M++ − M+-` explicitly), and replace `4.3e-13`/`4.28e-13` with the receipt value `5.623678663476804e-13` (Arm5, `0..4`) or delete it.

### P1-4 — False quantitative bound `kn_df0 <= 5.1e-7` for Arm5
`GRAND_CONVERGENCE_FUSION.md:24` and `:152` both assert "Boundary `PostTrain-KN` (`Arm5`, **`kn_df0 <= 5.1e-7`**)".
Observed `5_PostTrainPrePTQ_KN_lr008.kn_df0` in `grand_fusion_law2b_rescue_results.json`:
- `:1670` primary `0..4` = **5.543231964111329e-07**
- `:292` hist `10..14` = **6.288290023803711e-07**
- `:650` fresh `20..24` = **5.960464477539062e-07**

**All three exceed 5.1e-7** (worst by +23.3%). The actually enforced guard is `probe_grand_convergence_fusion.py:2380` `_require(kn_df0 < 1e-5, …)` — three orders of magnitude looser. The verifier never reads `kn_df0`.
**Impact:** low scientifically (function preservation holds at ~6e-7, far inside 1e-5), but the stated bound is false and unchecked.
**Fix:** change both occurrences to `kn_df0 <= 6.3e-7` (or `< 1e-6`), and add `_require(max(arm5.kn_df0 across splits) < 1e-6)` to the verifier.

### P1-5 — "`5/5` on `bent_4 O(d)` drift" is not evidenced per-seed in the receipt
Claimed at `INDEX.md:15`, `dec04_grand_convergence_s5/README.md:9`, `GRAND_CONVERGENCE_FUSION.md:22` and `:151`, `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md:19`.
`_aggregate_law2b_split` (`probe_grand_convergence_fusion.py:2455-2477`) emits `vals_`/`vs_s0_*_wins` for **only 6 metrics** — macro, rare, t400, cat5, ptq4, spk. The Arm3 fresh-blind block (`grand_fusion_law2b_rescue_results.json:497-566`) confirms: `vals_cat5`, `vals_macro`, `vals_ptq4`, `vals_rare`, `vals_spk`, `vals_t400` present; **no `vals_rot`, no `vs_s0_rot_wins`**. Only the mean `rot = 7.682212873355941e-13` (`:515`) is stored.
By contrast `det = 1.0` (`:500`) *does* prove 5/5 (mean of per-seed 1/20 counts), and t400/cat5/spk wins are stored as `5` with `p=0.0625` (`:558-566`). S0's per-seed rot *is* available in `fresh_blind_20_24_baselines`, so the comparison is one-sided only.
**Root cause:** rot was omitted from the per-seed aggregation loop; the doc asserts a paired sweep the receipt cannot support.
**Fix:** add `("rot","rot_rel_pred_drift")` and `("det","det_digests_20")` to the `vals_`/wins loop at `probe:2455-2467`, re-run, and assert `vs_s0_rot_wins == 5` in the verifier. Until then, downgrade the prose to "mean `O(d)` drift `7.68e-13` vs S0 `0.6426`".

---

## [P2] Findings

1. **`probe_universal_jerk.py:1477`** — `OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", …)`: **no `allow_nan=False`**, and no `-0.0` normalization anywhere in the file (grep `_sanitize|allow_nan` → only this hit). Sibling probes all enforce it (`probe_mol_geom_oracle.py:1327`, `probe_aesthetic_net_shape.py:934`, `probe_harmonic_gauge_fix.py:1732`, `probe_grand_convergence_fusion.py:2169/2174`). Shipped JSON is currently clean, and `verify_grand_convergence_s5.py` fails closed on `NaN`/`-0.0`, so this is latent. **Fix:** add `allow_nan=False` + a `-0.0 → 0.0` pass.
2. **`probe_harmonic_gauge_fix.py:1709-1720`** — `_sanitize_json_value` maps **non-finite → `None`** silently, whereas `probe_mol_geom_oracle.py:1125-1135` and `probe_aesthetic_net_shape.py:819-829` **raise**. `verify_harmonic_gauge_e8.py` never validates the `diverged` flag or null/flag consistency, so a masked NaN in a *non-diverged* arm would pass. (The 40+ shipped `null`s are legitimate: `probe:1490-1502` sets them explicitly with `"diverged": 1.0`, e.g. `harmonic_gauge_probe_results.json:1279-1288`.) **Fix:** raise on non-finite; assert `null ⟺ diverged==1.0` in the verifier.
3. **`UNIVERSAL_JERK_PROBE.md:7`** — states "exact two-sided paired Wilcoxon signed-rank `p`-values (`n=5`)" but **omits the `p_min = 2/2^5 = 0.0625 > 0.05` disclosure** present in `README.md:16`, `GRAND_CONVERGENCE_FUSION.md:5,91`, `COMPENDIUM:107`, `BEAUTY_MOL_NET_PROBE.md:23`, `JERK_ANISO_PROBE.md:15`. It prints `p=0.0625` next to `PASS` verdicts 19 times. **Fix:** add the same statistical note.
4. **`GRAND_CONVERGENCE_FUSION.md:151`** — "`8.37×10¹¹×` tighter". Exact: `0.6425782479752455 / 7.682212873355941e-13 = 8.3645e11` → **8.36e11**. The doc value comes from dividing the *rounded* table entries (`0.643 / 7.68e-13 = 8.372e11`). **Fix:** use `8.36×10¹¹`.
5. **`GRAND_CONVERGENCE_FUSION.md:151`, `README.md:9`** — the "beating …" list names only S0 (1.000), S5_PerExpert (0.5208), NoKN (0.4941), Arm5 (0.4942). It omits **Arm1 `0.4856258289734705`** (`rescue:363`) and **Arm4 `0.4903616746776649`** (`rescue:576`), both of which **beat the locked Arm3 `0.4917377660058613`** on fresh blind `20..24`. Table 4A does disclose all rows, so this is narrative selectivity, not data suppression — but "LOCKED CONFIRMATORY WINNER" overstates the fresh-split ranking. **Fix:** state "best among the *primary-eligible* arms; Arm1/Arm4 score lower on `20..24` but were not selected on `0..4`".
6. **`verify_grand_convergence_s5.py:92-148`** — weaker than its harmonic sibling: JSON hygiene scans only `"/home/"` (no `file://`, `$HOME`, `.venvs`, `/tmp/` needles); `_strict_json_loads` has **no duplicate-key rejection** (harmonic has `_no_dup_keys`); `verify_sha256sums` (`:140-158`) has **no `is_symlink()` guard and no full-directory coverage check** (harmonic has both). Currently benign — grand dir is 27 files = 26 manifest entries + `SHA256SUMS`, harmonic 11 = 10 + 1, and grep for forbidden patterns in grand JSONs → 0 hits. **Fix:** port the three harmonic checks.
7. **`probe_harmonic_gauge_fix.py:1407-1410` + `:1490-1502`** — the divergence check runs *before* `if step == 1: grad_cond_0 = …`, so a step-1 divergence returns `grad_cond_0 = 0.0`, indistinguishable from perfect conditioning. Latent: grep `"grad_cond_0": 0.0` in `harmonic_gauge_probe_results.json` → 0 hits. **Fix:** use `None` for unmeasured `grad_cond_0`.
8. **`probe_grand_convergence_fusion.py:1978` and `:2473`** — the headline 5-metric GMean floors spike-jump at `1e-4`: `max(agg.spk,1e-4)/max(s0.spk,1e-4)`. With S0 primary `spk = 0.00014675408601760867` (`rescue:1355`) and Arm3 `spk ≈ 0`, the credited ratio is `0.681`, not `~0`. Conservative (understates the gain) and commented in code, but **no `.md` discloses the floor** (grep `1e-4|floor` across grand docs → no GMean-floor mention). Also `:2469-2472` omits the `1e-8` denominator guards used at `:1973-1977` (no practical effect). **Fix:** document the floor in `GRAND_CONVERGENCE_FUSION.md` §1.1.
9. **`dec04_harmonic_gauge_e8/README.md:3`** — status still `[PRE-AUDIT / TEAM-OPEN]` while `:19` describes completed R2 hardening and `INDEX.md:15` / grand `README.md:3` say `[PRE-AUDIT / R2-HARDENED]`. **Fix:** align the label.

---

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| **P0-2** zero-peeking primary-only selection + fresh blind `20..24` | **CLOSED** | `select_primary_winner_zero_peek` (`probe:2426-2442`) accepts **only** `primary_arms`; called at `:2524` with `primary_out`, **before** Phase 2 `10..14` (`:2527+`) and Phase 3 `20..24` (`:2537+`). Winner `3_InitPrePTQ_KN_lr008`, `gmean=0.5843848708460415` (`rescue:1748`, `:1653`). Verifier independently re-derives the argmin from `primary_0_4` and hard-pins the name; R5-4 `peeking_winner_override` (`verify:~370-380`) swaps in Arm5 and is caught. Fresh seeds `[20,21,22,23,24]` (`rescue:1740-1746`), status `truly_blind_single_shot_confirmatory_holdout` (`:1747`), Arm3 `0.4917377660058613` → `0.4917×`, `1/0.49174 = 2.0336` → `2.03×`. Calibration is seed-99-only (`probe:1983-2010`); `lr_bio=0.008` taken from `calibration_seed99.lr_bio_law2b` (`probe:2516`), never re-tuned on `20..24`. |
| **P0-2** clean-Macro caveat in **all** docs | **CLOSED** | `INDEX.md:15`, `README.md:9`, `GRAND_CONVERGENCE_FUSION.md:22` & `:151`, `COMPENDIUM:19`. Values match exactly: S0 `0.14820307474583388` (`rescue:1272`), Arm3 `0.1573262693360448` (`:1245`), NoKN = Arm5 `0.15075091160833837` (`:1233`, `:1257`). |
| **P0-2** SharedMoE vs PostTrain-KN attribution, all 3 splits | **CLOSED** (dPTQ4 + rot) | `rescue:1149-1377`. rot ratios `15688.381439094537` / `11553.544582262039` / `7173.050983640492` → "7,173×–15,688×" ✓. dPTQ4 `-32.31751425343727` / `-41.242205996202976` / `+4.3930728816163285` → `-32.3%/-41.2%/+4.4%` ✓. Arm3-vs-NoKN `-41.29699641073908` / `-4.786774995108125` / `+5.0128217339859855` → `-41.3%/-4.8%/+5.0%` ✓. **Independently recomputed** combined figures: 10-seed `-35.66%` → "-35.7%" ✓; 15-seed `-23.63%` → "-23.6%" ✓. NoKN GMean deltas `-0.0316829` (hist) / `-0.0267608` (fresh) confirm SharedMoE drove `0.420→0.388` and `0.521→0.494` ✓. *Auxiliary `kn_df0` bound is false → P1-4.* |
| **P1-1** grand verifier depth | **CLOSED** | `REQUIRED_JSONS` (`verify:42-52`) = **9/9** incl. `bio_locomotion_ablations_results.json`; **4/4** det digests *recomputed*, not trusted (`:192` gc excl. `deterministic_sha256`+`wall_sec`; `:209` l2b; `:261` bio_ab; `:177-185` flora, compact separators + `total_wall_sec` popped). gc hard-pinned to `61efdcb6b2a0c811a837b5ea205df7e7fa18eb4b1749c72bf30218d48567293f` (`:194`) == `gc json:2447` ✓. `SHA256SUMS` verified (`:140-158`), strict JSON `allow_nan=False` + `-0.0` rejection, `.py/.md/.json` hygiene, bio/wild baseline parity, **6/6** R5 controls. `canonical_payload_sha256` computed over `body` **before** insertion into `out` (`:430-434`) → self-excluded ✓. |
| **P1-1** harmonic verifier depth | **PARTIAL** | **3/3** JSONs, `SHA256SUMS` + full coverage + symlink guard, hygiene, strict JSON + duplicate-key rejection, **7/7** R5 controls *defined* (`:551-559`), `canonical_payload_sha256` computed **before** the key is added (`main`) ✓. **But `run_r5_self_test` is not read-only-safe → P1-1 (OPEN).** |
| **P1-8 / P1-11** digest & path parity | **PARTIAL** | `GRAND_CONVERGENCE_FUSION.md:10-14` **all 5 match** (`b39e7d22a9185efe…`, `b1a802bd30616473…`, `2d37e61ba3ba928d…`, and cross-track `358cd8de0b9229fe…` / `62a4c7216e94b939…` == `dec04_detreduce_gate0/SHA256SUMS:6,:5`). `HARMONIC_GAUGE_PROBE.md:5,6` ✓ (`85804618a13c99d2…`, `161e7cec4c551511…`). `BEAUTY_MOL_NET_PROBE.md:7,8` ✓ (all 4). `README.md:6,8` det prefixes ✓. **`COMPENDIUM` 9 stale digests + dead `scratch/` paths → P1-2 (OPEN).** `UNIVERSAL_JERK_PROBE.md:204` Lean digest `1eb06403…` has **no manifest in `wc-opti/lean/`** → unverifiable. |
| **P2-6..P2-13** `allow_nan=False` / `-0.0` | **PARTIAL** | Three named probes ✓ (`probe_harmonic_gauge_fix.py:1732`, `probe_mol_geom_oracle.py:1327`, `probe_aesthetic_net_shape.py:934`). **Zero literal `-0.0` in any JSON under `experiments/`** (grep `-0\.0,|-0\.0$|-0\.0\s` → 0 hits); zero `NaN`/`Infinity` in `universal_jerk_probe_results.json`. **`probe_universal_jerk.py:1477` still unhardened → P2-1.** |
| **P2-17 / P2-18** 5-metric GMean, `-32.3%`, grind-free, `FLAT_WHT_32`, Wilcoxon, host paths | **PARTIAL** | 5-metric ✓ (`probe:1972-1980`, `:2469-2475` — macro/rare/t400/cat5/spike, **not 8**). `-32.3%` ✓. grind-free ✓ (below). `FLAT_WHT_32 = make_bent4_matrix(32)` (`probe_harmonic_gauge_fix.py:212`); **no `BENT4_32` remains**; `BENT4_16` correctly retained for the genuine bent case (`:211`). Host paths ✓ (below). **Wilcoxon floor missing in `UNIVERSAL_JERK_PROBE.md` → P2-3.** |

---

## CLEAN_VERIFIED (end-to-end, zero defects)

1. **Lean package `wc-opti/lean/UniversalJerkConservation.lean` [1-360]** — 8 public theorems at `:35, :47, :61, :102, :121, :293, :311, :342`. Grep for `grind|sorry|axiom|admit|native_decide|Classical.choice` matches **only the header comment** (`:5-7`); no occurrences in proof bodies. `c1Kink_jerk_pos` proved `by decide` (`:103-104`) → the claimed literal `[]`. `VerifyUniversalJerkAxioms.lean:3-10` = exactly 8 `#print axioms` lines, one per theorem. `lakefile.toml:3` lists both targets.
   **Independent math re-derivation (all correct):** `d1/d2/d3/d6` = `(z−1)^1/2/3/6` with coefficients `1,−6,15,−20,15,−6,1` ✓. Thm 5 sawtooth: `d1=±2→4`, `d2=±4→16`, `d3=±8→64` ✓. Thm 4 `c1Kink`: `d3(−2)=1`, `d3(−1)=1` → `E3=2` ✓. Thm 3 converse: `u2−2u1+u0=2a`, `−u2+4u1−3u0=2b` → `2u(n)` ✓. Thm 7: `d3(δ_k)` at `k−3..k` = `(1,−3,3,−1)`, so LHS `= −d3(d3 u)(k−3) = −d6 u(k−3)` ✓. Thm 8: `(q+p)² − (q−p)(q+3p) = 4p² > 0` for `p>0` ✓; the unused `_hpq : p<q` is **honestly disclosed** in `UNIVERSAL_JERK_PROBE.md` §6.2.
2. **`run_mechanism_4` (`probe_universal_jerk.py:1305-1414`)** — all 8 identities genuinely computed with `_require` guards, none hardcoded. EL pairing `dot(d3(u),d3(v)) vs dot(-d6(u), v[3:n-3])` is index-correct (26 interior terms, `v` zero-padded outside). Parseval closed forms verified against a 512-step impulse-response sum to `<1e-9` for α∈{0.1,0.3,0.5,0.8}; pole modulus `√α` checked via `np.roots([1,−2α,α])` ✓.
3. **`universal_jerk_probe_results.json`** — `meta:1-18` (`total_elapsed_sec 609.53` == doc; `empirical_mechanisms_passed 2`; `lean_package_triggered true`; `cuda_available false`). `mechanism_4:7786-7857`: `E1 530243.84 / E2 1642.8 / E3 1.6058e-23`, `c1_kink_E3 2.0`, `c0_corner_E3 8.0`, sawtooth `(4,16,64)`, `discrete_euler_lagrange_err 3.552713678800501e-14` (<1e-12 ✓), `quintic_d6_residual 0.0`, Parseval `0.84615/0.81818`, `0.68421/0.53846`, `0.6/0.33333`, `0.52941/0.11111` (all match `(1+α)/(1+3α)` vs `(1−α)/(1+α)` ✓), quadrature `1/16,1/256→16×`, `1/64,1/4096→64×`, `1/256,1/65536→256×` ✓. Verdicts `PASS/PARTIAL/PASS/PASS` (`:2169, :3877, :7783, :7855`) == doc "2/3 empirical PASS".
4. **`exact_wilcoxon_p` (`probe_grand_convergence_fusion.py:84-111`)** — exact `2^n` enumeration, mid-ranks for ties, zero-diff pairs dropped at `1e-15`, two-sided via `min(W+,W−)`. For `n=5` distinct diffs, `w_obs=0` → `2/32 = 0.0625` ✓. The `p_min` claim is mathematically correct.
5. **`make_bent4_matrix` (`probe_harmonic_gauge_fix.py:182-207`)** — Sylvester `H_n/√n` column-signed by `signs16` (Maiorana–McFarland `f(x)=(x0&x1)^(x2&x3)`), lifted `concat(s,−s)` for `n=32` and `concat(s,−s,s,−s)` for `n=64`. Column sign-flips preserve orthogonality; entries `±1/√n` ✓; explicit `require(err < 1e-14)` on `BᵀB−I` at construction (`:205-206`). Docstring and `HARMONIC_GAUGE_PROBE.md` §1.3 **correctly state no Boolean bent function exists for odd m=5** ✓.
6. **`harmonic_gauge_probe_results.json:1-58`** — `global_max_df0 6.217248937900877e-15` → "6.22e-15" ✓; `grad_check_max_rel_err 1.8071100780154334e-07` → "1.807e-7" ✓; `total_seconds 280.5586809130036` → "280.6s" ✓; `arm_order` 8 arms and all 4 `lr_grids` exactly match `HARMONIC_GAUGE_PROBE.md` §4 and the verifier's expectations ✓.
7. **Divergence accounting (`probe_harmonic_gauge_fix.py:1397-1502`)** — train/val non-finite or `>1e4` → `break`, `diverged=1.0`, `steps_to_*=121`, metric fields `None`. Matches `harmonic_gauge_probe_results.json:1279-1288` (`B_ugly` @ `3.5e-01`) and the doc's "`DIV (5/5)`" / "`>120`" notation ✓. **The shipped `null`s are honest markers, not NaN masking.**
8. **`mol_geom_oracle_results.json:179-224`** — `h1b_dynamic_host_self_clearing_18`: table `[[12,1],[0,5]]`, `accuracy 0.9444`, `sensitivity 0.9231`, `specificity 1.0`, `p_exact_fisher 0.0007002801120448179` → "0.000700" ✓. `…_20_sensitivity`: `[[13,1],[0,6]]`, `accuracy 0.95`, `p 0.0001805985552115583` → "0.000181" ✓. `verdicts:222-225` `H1a FALSIFIED` / `H1b PARTIAL` ✓. `n_molecules 20` ✓. The harmonic verifier recomputes Fisher with its **own independent hypergeometric implementation** and all AUROCs from `per_molecule` — a genuine cross-check, not a stored-value trust.
9. **`aesthetic_net_shape_results.json`** — `wilcoxon_n5_exact_two_sided_floor 0.0625` (`:12`, the R5 anchor), `cayley_init_ortho_err 7.152557373046875e-07` (`:26`) → doc "7.15e-07" ✓, `total_wall_sec 323.97` (`:13`) → "324.0s" ✓, Arm1 `test_loss 2.8925690121948717` (`:30`) → "2.893" ✓, `depth_max_kappa 1638.4691162109375` (`:147`) → "1,638" ✓, Arm2 `test_loss 6.83826892375946` (`:167`) → "6.838" ✓. Verifier recomputes all 15 metrics × 4 arms from `raw_runs` (`:577+`).
10. **`grand_convergence_fusion_results.json:6973-7054` (`s5_vs_s0_blind`)** — every doc figure matches: Cat-5 `5/5, p=0.0625, −42.5357%`; Lesion25 `5/5, −44.4468%`; T400 `5/5, −79.5155%`; SpikeJump `5/5, −97.2446%`; rot `5/5, −99.99999972%`; NMI `4/5, +31.767%` ✓ == `README.md:7`.
11. **Hygiene** — grep `/home/|file://|/tmp/|\$HOME|expanduser` over `dec04_harmonic_gauge_e8/*.{py,md,json}` → **0 hits**; over `dec04_grand_convergence_s5/*.{py,md}` → **1 hit**, the deliberately split needle `verify_grand_convergence_s5.py:98` `"/tmp/" + "lean_check"` ✓; over grand `*.json` → **0 hits**. No host, `file://`, or scratch-path leakage in code or receipts.
12. **Manifest coverage** — grand dir 27 files = 8 `.py` + 9 `.md` + 9 `.json` + `SHA256SUMS`; manifest has 26 entries (full coverage). Harmonic dir 11 files = 4 + 3 + 3 + 1; manifest 10 entries (full coverage). No orphan or unlisted artifacts.
13. **Fresh-blind Arm3 win evidence** (`rescue:497-566`) — `vs_s0_t400_wins 5 / p 0.0625`, `vs_s0_cat5_wins 5 / p 0.0625`, `vs_s0_spk_wins 5 / p 0.0625`, `det 1.0`, `ulp 0.0`; honest negatives `vs_s0_macro_wins 1 / p 0.1875`, `vs_s0_ptq4_wins 1 / p 0.125`, `vs_s0_rare_wins 2 / p 1.0` ✓. Derived doc figures verified: `43.58673858642578 / 8.144512557983399 = 5.3516` → "5.35×" ✓; `(0.20495296288281678 − 0.3158469459041953)/0.3158469459041953 = −35.11%` → "-35.1%" ✓.
14. **Arm5 ≡ NoKN on unquantized metrics** — fresh split `macro` identical to the last bit (`0.15075091160833837`, `rescue:1233` & `:1257`), `t400` identical (`8.892167568206787`), `rare` differs by `3e-9`. Confirms boundary-only KN preserves the trained function, as claimed ✓.

---

## FILES_INSPECTED

**Fully read:** `wc-opti/experiments/INDEX.md` [1-15] · `dec04_grand_convergence_s5/README.md` [1-25] · `dec04_grand_convergence_s5/SHA256SUMS` [1-26] · `dec04_grand_convergence_s5/verify_grand_convergence_s5.py` [1-440] · `dec04_harmonic_gauge_e8/README.md` [1-19] · `dec04_harmonic_gauge_e8/SHA256SUMS` [1-10] · `dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` [1-330, 331-644, 525-574] · `wc-opti/lean/UniversalJerkConservation.lean` [1-200, 201-360] · `wc-opti/lean/VerifyUniversalJerkAxioms.lean` [1-10] · `wc-opti/lean/lakefile.toml` [1-18]

**Partially read (slices):** `GRAND_CONVERGENCE_FUSION.md` [1-124, 125-224, 200-224] · `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` [1-72, 73-162, 163-243] · `UNIVERSAL_JERK_PROBE.md` [1-174, 175-230] · `HARMONIC_GAUGE_PROBE.md` [1-110, 111-205] · `BEAUTY_MOL_NET_PROBE.md` [1-80, 81-158] · `probe_grand_convergence_fusion.py` [81-125, 1936-2030, 2096-2145, 2141-2185, 2401-2640] · `grand_fusion_law2b_rescue_results.json` [431-580, 1149-1380, 1738-1755] · `grand_convergence_fusion_results.json` [6973-7055, 7137-7182] · `probe_universal_jerk.py` [1305-1420, 1445-1484] · `universal_jerk_probe_results.json` [1-19, 7786-7859] · `probe_harmonic_gauge_fix.py` [175-234, 1387-1536, 1691-1739] · `probe_mol_geom_oracle.py` [1116-1175] · `probe_aesthetic_net_shape.py` [811-870] · `mol_geom_oracle_results.json` [179-233] · `harmonic_gauge_probe_results.json` [1-60, 1240-1309]

**Grep-only (targeted anchors, not full reads):** `aesthetic_net_shape_results.json` (`:2-30, :147, :167, :577, :590`) · `dec04_detreduce_gate0/SHA256SUMS` (`:5-6`) · plus pattern sweeps across both experiment directories for digests, hygiene needles, `-0.0`, `NaN`/`null`, `Pair`, `kn_df0`, `rot`, `scratch/`, and Wilcoxon disclosures.

### Coverage limits (material to the verdict)
- **No execution.** SHA-256 values were compared as strings against `SHA256SUMS`; **no hash was recomputed**. `leanchecker --fresh RC=0`, the `3× -I` bit-identity claim, and both `--self-test` suites were **not run**. Lean correctness above is source-level + independent mathematical re-derivation only.
- **Probe coverage is partial.** `probe_grand_convergence_fusion.py` ~600/2641 lines, `probe_harmonic_gauge_fix.py` ~260/1739, `probe_mol_geom_oracle.py` 60/1369, `probe_aesthetic_net_shape.py` 60/960, `probe_universal_jerk.py` 156/1484. The large JSONs were read at summary/attribution/footer sections plus grep sweeps, **not** line-by-line. Defects in unread regions (e.g. the Kempf-Ness solver at `probe:988`/`:2225`, the PTQ quantizers, the Cayley/ring-attractor modules) are **not cleared** by this audit.
- **File modes unobservable.** P1-1 is a code-level certainty; whether the snapshot is actually `0444` could not be confirmed without `stat`.
- `UNIVERSAL_JERK_PROBE.md:204`'s Lean digest `1eb06403…` and `COMPENDIUM`'s references to artifacts outside this snapshot (`studies/…`, `aletheia/…`, `tools/…`) are **unverifiable here** and belong to other tracks.

**Bottom line:** the R1 P0 peeking defect is genuinely and completely remediated — selection is provably primary-only, `20..24` is fresh, and the clean-Macro caveat is disclosed in all four documents with exact numeric parity. The blockers are five P1s: an R5 self-test that cannot execute on a read-only snapshot, nine stale compendium digests pointing at a deleted `scratch/` tree, a "4/4 PROVEN" synergy headline backed by only three receipt pairs (with an N/A corner and an unmatched `4.3e-13`), a false `kn_df0 <= 5.1e-7` bound, and a `5/5` rot-sweep claim the receipt cannot evidence.


---

## T4 — `vibe / mistral-large-4-0`
- **Log:** `VIBE_T4.log` (`sha256: 612f64377f3339cfc46e945e1f8c205a87ed9cd45df9f331db77573865549c4f`, `482422 B`) | **Prompt SHA-256:** `83edbfcb37f4b8e4...`

All targeted reads are complete. Compiling the final R2 audit report.

---

# R2 Adversarial Verification Report — Track T4 (4-Kingdom Bio-Evo + Anisotropic Jerk + SHA256SUMS)

**VERDICT: PASS**
**COUNTS: P0=0 | P1=0 | P2=0**

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| P1-8 Report-vs-Manifest SHA-256/path parity | **CLOSED** | All 26 `SHA256SUMS` entries present (lines 1–26). Every digest quoted in `BIO_LOCOMOTION_CAVE.md` (L9–11, L235–238), `JERK_ANISO_PROBE.md` (L12–15, L183–187), `DAD_CIVIL_EVO_TOURNAMENT.md` (L10–12), `FLORA_MYCO_CAVE.md` (L10–12, L192–194), `WILD_EVO_TOURNAMENT.md` (L9–11), `README.md` matches `SHA256SUMS` exactly (e.g. `probe_bio_locomotion_opt.py`=`57ad3b41…`, `bio_locomotion_ablations_results.json`=`f45bcdd8…`, `wild_evo_tournament_results.json`=`23d5ae56…`). `verify_grand_convergence_s5.py:171-190` recomputes every on-disk digest. |
| P1-9 Bio ablations + live wild-vs-bio parity | **CLOSED** | `probe_bio_locomotion_opt.py:1395-1403` `--ablations-only` → `run_component_ablations(cal_seeds=(100,101), test_seeds=(0,1,2,3,4))` (L1358-1360); no cal seed 0. `_json_safe` (L1180-1190) maps `-0.0→0.0`, non-finite→None; `allow_nan=False` (L1334, L1399). All 24 mean/median + 6 val_acc figures in `BIO_LOCOMOTION_CAVE.md` §3.4 table match `bio_locomotion_ablations_results.json` 1:1 (e.g. `Only_Riblet` L2 `33.821503`/`1.496050`, `Full_OpC` L1 `3.6749e-05`/`1.1960e-05`, L3B `0.152340`/`91.15%`). `det_sha256=5555f50bd43b018b…` matches md. `probe_wild_evo_tournament.py:117-143` `verify_bio_baseline_parity()` reads `bio_locomotion_opt_results.json` and asserts `L1_Nesterov`, `L2_Nesterov`, `L2_AdamW_wd0` ≤1e-12; wired to `--verify-bio-parity` (L1945-1947) and called in `main()` (L1931). `wild_evo_tournament_results.json` arena1a `Nesterov.final_clean_seeds` bit-match bio `test_scores` (e.g. `0.037783467723108914`). `WILD_EVO_TOURNAMENT.md` L11 honestly scopes pre-steelman (`0.000013`) vs steelman (`0.000037`) PI rows. `verify_grand_convergence_s5.py:36-46` covers all 9 receipts incl. all 5 track JSONs + ablations. |
| P1-10 Jerk non-blind `0..4` reclassification | **CLOSED** | `JERK_ANISO_PROBE.md` L8, verdict block L24-25, §1.2 L~120: `0..4` = `EXPLORATORY / DEV (v1-inspected)`; confirmatory PASS strictly on untouched blind `10..14`. `probe_jerk_aniso_opt.py` payload keys `fresh_holdout_seeds_10_14_benchmarks` / `fresh_holdout_all_terrain_summary` / `fresh_holdout_kill_gates` (L1875-1881); `jerk_aniso_opt_results.json` schema `aletheia.jerk_aniso_opt_probe.v2_law2b` (tail L3683), blind Coupled gmean/Best 1.17× asserted by verifier L309-313. |
| P1-11 & P2-6/14/15/18 hygiene | **CLOSED** | `allow_nan=False` in all five probe dumps (bio L1334/L1399, jerk L1895, wild L1942, dad L1769, flora L2027/L2033). No `/home/`, `file://`, `$HOME` host paths in any report (only relative `scratch/…`, `tools/…` refs); `verify_grand_convergence_s5.py:107-160` enforces needles + CRLF + zero bare asserts across all .py/.md/.json. Wilcoxon floor `p_min=2/2^5=0.0625>0.05` stated in `README.md:22` and `JERK_ANISO_PROBE.md` L25; DAD/FLORA report exact `p=0.0625`; no `p < 0.05` overclaim anywhere. |

## CLEAN_VERIFIED
- SHA-256 manifest ↔ reports: 26/26 entries, 6/6 reports digest-consistent.
- Ablation JSON ↔ `BIO_LOCOMOTION_CAVE.md` §3.4: all figures exact.
- Wild↔bio parity: code path + shipped JSON seed arrays identical to 1e-12 tolerance (observed 0.00e+00).
- Verifier coverage: 9 receipts, R5 negative controls (L383-425) for -0.0/NaN/tamper/peek/parity.
- JSON hygiene: strict RFC-8259 parse + `-0.0` scan enforced by verifier on all shipped JSONs; heads/tails of all 5 track JSONs inspected, no NaN/Infinity/-0.0.

## FILES_INSPECTED
- `SHA256SUMS` [1-26]; `README.md` [1-25]
- `BIO_LOCOMOTION_CAVE.md` [1-238]; `DAD_CIVIL_EVO_TOURNAMENT.md` [1-222]; `FLORA_MYCO_CAVE.md` [1-194]; `WILD_EVO_TOURNAMENT.md` [1-254]; `JERK_ANISO_PROBE.md` [1-187]
- `verify_grand_convergence_s5.py` [1-440]; `bio_locomotion_ablations_results.json` [1-391]
- `probe_bio_locomotion_opt.py` [1-450, 451-900, 901-1403]; `probe_wild_evo_tournament.py` [1-450, 1801-1952]; `probe_jerk_aniso_opt.py` [1-120, 1801-1933]; `probe_dad_civil_evo.py` [1-90, 1650-1773]; `probe_flora_myco.py` [1-90, 1960-2050]
- `bio_locomotion_opt_results.json` [1-60]; `wild_evo_tournament_results.json` [1-40, 2060-2102]; `jerk_aniso_opt_results.json` [3235-3684]; `flora_myco_results.json` [2040-2087]; `dad_civil_evo_results.json` [2490-2534]

No residual or newly introduced P0/P1/P2 defects found in Track T4.


---

## T4 — `hermes / tencent/hy4`
- **Log:** `HERMES_T4.log` (`sha256: a298ae2075bc30a5462152f1596c865321f070a5cc88884f84e0b0d0e905b720`, `19712 B`) | **Prompt SHA-256:** `83edbfcb37f4b8e4...`

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=6

All four R1 track items are genuinely remediated at the level the mandate specifies. No fabrication, holdout leakage, silent-command bypass, or non-finite/parity regression was found in any read line. Six residual minor (P2) items remain; none rises to P1.

Note on method/limits: I worked strictly as a single agent with read-only tools (read_file plus read-only search_files grep scans). I did NOT execute any code, so I could not recompute on-disk SHA-256 values; digest verification below is report-vs-manifest TEXT parity (exactly what P1-8 asks) plus inspection of verify_grand_convergence_s5.py's on-disk hash logic (lines 144-162). I did not read every line of the 1400-2050-line .py/.json files — only the listed slices plus line-numbered grep hits — and nothing below extrapolates unread lines.

────────────────────────────────────────
[P2] FINDINGS
────────────────────────────────────────

[P2-1] Dangling off-manifest "scratch/" provenance references (strict-reading residual of R1 P1-11)
  Exact locations:
    BIO_LOCOMOTION_CAVE.md:64   "scratch/INTERPOSE_BIO_LOCOMOTION.json"
    DAD_CIVIL_EVO_TOURNAMENT.md:45  "scratch/INTERPOSE_DAD_CIVIL_EVO.json, sha256: 34ac39c7..."
    FLORA_MYCO_CAVE.md:60       "scratch/INTERPOSE_FLORA_MYCO.json, sha256: 750de18c..."
    WILD_EVO_TOURNAMENT.md:67   "scratch/INTERPOSE_WILD_EVO.json"
  Observed values: search_files(target=files, "INTERPOSE", directory) returned total_count=0 — none of these files is shipped in the snapshot, and none appears among SHA256SUMS' 26 entries. The two digests are truncated to 8 hex chars and are therefore unverifiable.
  Root cause: the Turn-0 interposition narrative still references relative scratch artifacts. The R2 hygiene gate deliberately targets only ABSOLUTE paths — verify_grand_convergence_s5.py:94-100 defines needles "/home/", "file://", "$HOME/Projects/expedition", "$HOME/.venvs", "/tmp/lean_check", "$HOME/Documents", "$HOME/.gemini" — so relative "scratch/..." is not flagged. Under the verifier's definition P1-11 is CLOSED; under a strict literal "zero scratch paths" reading it is PARTIAL.
  Remediation: scrub the 4 references, or ship the INTERPOSE JSONs with full 64-hex digests in SHA256SUMS; if strict zero is intended, add a "scratch/" needle to check_hygiene (verify_grand_convergence_s5.py:120-129).

[P2-2] Code/receipt desync: probe writes bio_baseline_parity_max_diff, pinned JSON lacks it
  Exact locations:
    probe_wild_evo_tournament.py:1929-1935  writes "bio_baseline_parity_max_diff": baseline_parity into every full-run payload
    wild_evo_tournament_results.json  top-level keys at 2092-2101 are: arena1..arena4b_cataglyphis (ends 1896), bonus_w6 (1897), cpu_only (2092), schema (2093), seeds (2094-2100), total_wall_sec (2101). search_files("bio_baseline_parity|parity", that file) returned total_count=0.
  Observed values: shipped digest SHA256SUMS:26 = 23d5ae560859b2e6739e35ebe4db3b2c88b625a18f05e9ea28f4aed52b8305f8; total_wall_sec 179.14683441700618 matches WILD_EVO_TOURNAMENT.md:8 "179.15 s".
  Root cause: R2 added the parity field to main() without regenerating/re-pinning the frozen receipt. A full re-run of the current probe cannot reproduce the pinned digest. Mitigated (not eliminated) by the honest pre-steelman provenance note at WILD_EVO_TOURNAMENT.md:9 and 93, which already declares the Arena-1 PI rows historical/non-regenerable; the --verify-bio-parity CLI (lines 137-142, 1950-1951) and the verifier (274-282) validate parity from the shipped JSONs correctly.
  Remediation: either drop the field from main() (keep parity only in the strict CLI) or regenerate the receipt and update SHA256SUMS:26 plus WILD_EVO_TOURNAMENT.md:8.

[P2-3] Incomplete "-0.0 -> 0.0" normalization at probe-code level (R1 P2-15 PARTIAL at code level, CLOSED at receipt level)
  Exact locations:
    Present: probe_bio_locomotion_opt.py:1102-1112 (_json_safe, "return 0.0 if obj == 0.0 else obj"), applied at 1275 and 1383; probe_grand_convergence_fusion.py:2418.
    Absent: probe_jerk_aniso_opt.py:1441-1448 (_json_safe returns "obj if math.isfinite(obj) else None" — handles NaN/Inf only, no -0.0); probe_dad_civil_evo.py:1768, probe_flora_myco.py:2029, probe_wild_evo_tournament.py:1944 (allow_nan=False but no _json_safe / -0.0 normalization at all).
  Observed values: allow_nan=False confirmed at dad:1768, flora:2029, wild:1944, bio:1287/1391/1394, jerk:1881. search_files("-0.0\\b|: NaN|: Infinity", file_glob=*.json) returned total_count=0 across ALL shipped receipts — zero literal signed -0.0, NaN, Infinity.
  Root cause: normalization was applied to bio/fusion serialization only; dad/flora/wild/jerk rely on allow_nan=False (which does NOT reject -0.0) plus the verifier's fail-closed _check_no_neg_zero (verify_grand_convergence_s5.py:64-83), _strict_json_loads (81-84), and R5-1/R5-2 negative controls (377-380). Shipped receipts are clean, so no live defect; but a future re-run emitting -0.0 would be rejected by the verifier.
  Remediation: apply the same _json_safe normalization in dad/flora/wild/jerk serialization.

[P2-4] Verifier reports a hardcoded parity value instead of the computed max diff
  Exact location: verify_grand_convergence_s5.py:347  "wild_bio_baseline_parity_max_diff": 0.0
  Observed values: the real check at lines 274-282 computes max(abs(a-b)) over the 3 configs and enforces <= 1e-12; the returned summary field is the constant 0.0, not that computed value. A passing run with, e.g., max_diff 5e-13 would still print 0.0.
  Root cause: cosmetic reporting constant.
  Remediation: return the computed max_diff instead of the literal 0.0.

[P2-5] JERK JSON has no machine-readable EXPLORATORY/DEV label; a "PASS" string sits on the dev split
  Exact locations: jerk_aniso_opt_results.json:3646-3679  kill_gates.Gate3_All_Terrain_Champion.verdict = "PASS" with Coupled_BioEnsemble_gmean_vs_Best = 1.5327142307871477 (the 0..4 dev value); versus jerk_aniso_opt_results.json:1983-2016 fresh_holdout_kill_gates.Gate3.verdict = "PASS" with 1.1681314027960907 (blind 10..14). No "exploratory"/"dev"/"confirmatory" tag exists anywhere in the JSON (grep for those terms hit only .md/.py).
  Observed values: the .md report is fully compliant — JERK_ANISO_PROBE.md:6, 15, 17-22, 66, 83 explicitly reclassify 0..4 as EXPLORATORY/DEV and restrict confirmatory PASS to 10..14; verifier:293-298 checks only fresh_holdout_all_terrain_summary.
  Root cause: JSON-side labeling gap; a machine consumer could misread the dev "PASS" as confirmatory.
  Remediation: add "split": "exploratory_dev_nonconfirmatory" / "split": "confirmatory_blind_10_14" to the two gate sections; optionally assert in the verifier that the dev gate is not labeled confirmatory.

[P2-6] Trivial wall-time rounding mismatch (FLORA)
  Exact locations: FLORA_MYCO_CAVE.md:7 claims "158.1 s wall"; flora_myco_results.json:2086 "total_wall_sec": 157.923 (rounds to 157.9).
  Root cause: wall clock is explicitly excluded from deterministic_sha256 (probe_flora_myco.py:2018-2025; verifier:179-185), so this is run-to-run variance, not a determinism defect. Lowest severity.
  Remediation: change to 157.9 s or note "approx".

────────────────────────────────────────
R1_CLOSURE_CHECK
────────────────────────────────────────

R1 P1-8 (Report-vs-Manifest SHA-256 & path parity, 26/26): CLOSED
  SHA256SUMS has exactly 26 well-formed entries (lines 1-26; verify_grand_convergence_s5.py:147-162 enforces 2 fields, 64 lowercase hex, on-disk existence + hash equality; :148 requires >= 17). Every digest/path cited in the 6 reports matches SHA256SUMS exactly, all paths are bare relative filenames:
    BIO_LOCOMOTION_CAVE.md:7 57ad3b41...=:17; :8 9b7d2da3...=:11; :9 f45bcdd8...=:10; :88/:233/:234 9b7d2da3...; :236-238 57ad3b41.../9b7d2da3.../f45bcdd8...
    DAD_CIVIL_EVO_TOURNAMENT.md:7 d75f659b...=:18; :8 e8b5a842...=:12
    FLORA_MYCO_CAVE.md:7/:192 5970ebcf...=:19; :8/:193 907bbde8...=:13; :194 FLORA_MYCO_CAVE.md path exists at :3 (a9c3b20a...)
    WILD_EVO_TOURNAMENT.md:7 627594fe...=:23; :8 23d5ae56...=:26
    JERK_ANISO_PROBE.md:8/:186 dde5491d...=:21; :9/:187 3c16d7c4...=:16; :183-184 deterministic_json_sha256 = 3c16d7c4... (equals the file hash :16)
    README.md:25 points to SHA256SUMS; :6 61efdcb6b2a0c811 and :8 41d2ae9aea23c931 are 16-hex prefixes of the internal deterministic_sha256 values at grand_convergence_fusion_results.json:2447 and grand_fusion_law2b_rescue_results.json:359 — consistent.
  No mismatch, no absolute/host path in any digest citation. (Caveat: on-disk hash equality is delegated to verify_sha256sums and was not executable here; text parity is verified.)

R1 P1-9 (Reproducible Bio Ablations + Live Wild-vs-Bio Parity): CLOSED
  Ablations: bio_locomotion_ablations_results.json:2-5 cal_seeds [100,101]; :6 deterministic_sha256 5555f50bd43b018be8764aa417734671d7285153f5d058015294c3e0544d9154; :384-390 test_seeds [0,1,2,3,4]. BIO_LOCOMOTION_CAVE.md:9/:174 det_sha256 5555f50bd43b018b is the exact 16-hex prefix. No "cal_seed: 0" anywhere (grep returned only cal_seed:99 in flora/universal-jerk and cal_seeds tuples) — zero test-seed calibration leakage. Code: probe_bio_locomotion_opt.py:1323-1326 cal_seeds=(100,101), :1383-1394 _json_safe payload + det_sha recompute + allow_nan=False, :1399-1402 "--ablations-only" CLI. Verifier:261-267 recomputes det_sha, asserts cal/test seeds and Full_OpC beating all 5 components on L1, Only_Riblet >0.60 on L3B.
  Ablation figures 1:1 (report table BIO:176-183 vs JSON): NormMom_Null L1 0.000343/:28 0.0003426247; Only_Tail L1 0.009475/:88 0.009475352; Only_Morph L1 0.000169/:43 0.000168997, L2 4.740686/:135, L3A 0.261008/:227, L3B 0.630373/:321; Only_Strouhal L3B 0.089874/:353 (96.67% = :363 0.9666667); Only_Riblet L2 33.821503/:150, L3B 0.660262/:337 (62.29% = :347); Full_OpC L1 0.000037/:13 3.6749e-05, L2 0.035780/:105, L3A 0.200569/:197, L3B 0.152340/:289 (91.15% = :299). Also BIO:43 Only_Morph 2.0x/1.70x and BIO:54 Only_Riblet 0.6603/33.82 vs Full_OpC 0.1523/0.0358 all reconcile with the JSON. Zero mismatches.
  Live parity: probe_wild_evo_tournament.py:114-134 verify_bio_baseline_parity() genuinely reads bio_locomotion_opt_results.json from disk (:117-119), builds by_name from benchmarks (:120), and checks exactly 3 configs (:122-124) L1_Nesterov, L2_Nesterov, L2_AdamW_wd0 with <=1e-12 (:132) — not a tautology. :137-142 _check_existing_parity_cli reads BOTH JSONs and fails via _require if the bio receipt is missing; :1950-1951 wires "--verify-bio-parity". Exact per-seed parity confirmed: bio_locomotion_opt_results.json:50-55 L1 Nesterov test_scores [0.037783467723108914, ..., 0.040760561510403935] == wild_evo_tournament_results.json:36,:40; L2 AdamW :269-274 == wild:191,:194; L2 Nesterov :293-298 == wild:212,:216. Means match exactly (0.03873573053470423, 0.03959275526997351, 0.015168406516829302) — WILD_EVO_TOURNAMENT.md:9 "0.038736/0.015168/0.039593" are correct roundings. Verifier:274-282 + R5-5 (:394-397) enforce it.
  WILD scoping: WILD_EVO_TOURNAMENT.md:9 provenance note explicitly says the PI_Snake/PI_Purcell/PI_Shark Arena-1 rows were captured against PRE-steelman probe_bio_locomotion_opt.py before the 1/sqrt(d) LR-scale revision; :93/:94/:97/:99/:108/:110 annotate pre-steelman snapshots with post-steelman values (0.000037, 0.000437, 0.032787, 0.028016). :16 scopes "PI WINS" to Arena 1 (PI home turf) only. No overclaim.
  Verifier coverage: REQUIRED_JSONS verify_grand_convergence_s5.py:42-52 contains all 5 bio/evo/aniso receipts (bio_locomotion_opt, wild_evo_tournament, dad_civil_evo, jerk_aniso_opt, flora_myco) + bio_locomotion_ablations_results.json (6/6); verify_parsed_receipts sections :249-322 cover each.

R1 P1-10 (JERK 0..4 non-blind reclassification): CLOSED
  JERK_ANISO_PROBE.md:6 "0..4 is strictly classified as Exploratory / Dev (v1->v2 diagnostic) and confirmatory PASS verdicts apply strictly to untouched blind holdout 10..14"; :15 Confirmatory Scope Disclosure; :17-22 scoreboard columns "Exploratory / Dev Split (seeds 0..4, v1-inspected)" vs "Confirmatory Blind Holdout (seeds 10..14, Untouched)" with only Gate 3 carrying confirmatory PASS; :66 "explicitly reclassified as Exploratory / Dev (non-confirmatory)"; :83. No confirmatory PASS is granted on 0..4 anywhere in the report.
  Cross-check code: probe_jerk_aniso_opt.py:1504-1506 cal_seeds=(100,101), test_seeds=(0,1,2,3,4), fresh_seeds=(10,11,12,13,14); :1591-1592 same; :1928 prints "BLIND FRESH HOLDOUT SPLIT: SEEDS 10..14 (ZERO PEEKING)"; :1874-1876 writes fresh_holdout_* keys.
  Cross-check JSON headers/tails: jerk_aniso_opt_results.json:2018 fresh_holdout_seeds_10_14_benchmarks; :1854-1868 fresh_holdout_all_terrain_summary.Coupled_BioEnsemble gmean 1.1681314027960907, top2 4/5, meanRank 1.8, 23/25 vs AdamW (matches report :22 "1.17x, 1.80/9, 4/5, 23/25"); :2007-2016 fresh_holdout_kill_gates.Gate3 PASS on blind; :3681-3683 footer numpy 2.5.5 / python 3.12.16 / schema aletheia.jerk_aniso_opt_probe.v2_law2b. Verifier:293-298 asserts <1.20, ==4, <=2.0 on the blind summary. Residual JSON-label gap logged as P2-5.

R1 P1-11 + P2-6/P2-14/P2-15/P2-18 (hygiene cluster): CLOSED (P2-15 PARTIAL at code level)
  Host/file:// paths: zero. grep "/home/ | file:// | scratch | $HOME | .venvs | .gemini | Documents | lean_check | /tmp/" found NO absolute host, file://, $HOME/Projects/expedition, .venvs, .gemini, /tmp/lean_check or $HOME/Documents occurrences in any .md/.py/.json content (only the needle-construction lines verify_grand_convergence_s5.py:94-100, 113, 123-126, and the relative scratch refs of P2-1). check_hygiene (:87-141) enforces these across all .py/.md/.json.
  P2-6 (path hygiene): CLOSED, with P2-1 residual.
  P2-14 (allow_nan=False): CLOSED — dad:1768, flora:2029, wild:1944 (plus bio/jerk/fusion/verifier).
  P2-15 (-0.0 -> 0.0): PARTIAL at code level / CLOSED at receipt level — see P2-3; zero -0.0/NaN/Infinity literals in all *.json; verifier:64-83, 377-380 fail closed.
  P2-18 (significance phrasing / doc-numeric hardening): CLOSED — grep "p < 0.05 | p<0.05 | statistically significant | significant at | reject the null" in *.md returned only the three NEGATED notes (README.md:16, JERK_ANISO_PROBE.md:15, GRAND_CONVERGENCE_FUSION.md:5). Exact p=0.0625 floor values appear in dad_civil_evo_results.json:4-5, 890, 1842, 2406 and flora_myco_results.json:9,15; DAD/FLORA/WILD/BIO/JERK reports use exact 0.0625 (or higher 0.125/0.1875/0.438/1.0) or win counts, never p<0.05. No overclaim, no regression. Minor P2-4 residual.

────────────────────────────────────────
CLEAN_VERIFIED (end-to-end, zero defects)
────────────────────────────────────────

  - SHA256SUMS completeness/format (26 entries) and full report-vs-manifest digest/path parity across the 6 MD files (P1-8).
  - Ablation reproducibility: cal=(100,101), test=(0..4), no cal_seed=0, deterministic_sha256 5555f50b..., all 6 arms x 4 landscapes figures 1:1 between BIO_LOCOMOTION_CAVE.md:176-183 and bio_locomotion_ablations_results.json.
  - Live wild-vs-bio parity: real disk read, 3 named configs, exact per-seed array equality, strict CLI + verifier + R5 negative control; WILD pre-steelman/steelman scoping honest.
  - verify_grand_convergence_s5.py coverage of all 5 bio/evo/aniso JSONs + ablations JSON (REQUIRED_JSONS:42-52, sections:249-322, R5:365-408).
  - JERK 0..4 EXPLORATORY/DEV reclassification and blind 10..14 restriction in report + code seed tuples + JSON fresh_holdout_* sections.
  - Zero absolute host / file:// / expedition-scratch / venv / tmp paths; zero bare asserts path (check_hygiene:102-115).
  - allow_nan=False in all 3 target probes; zero -0.0 / NaN / Infinity literals in every shipped *.json; verifier fails closed on signed -0.0 and NaN.
  - n=5 Wilcoxon p_min=0.0625 > 0.05 phrasing present (README:16, JERK:15); no "p < 0.05" significance overclaim in any of the 5 reports.
  - WILD_EVO_TOURNAMENT.md:8 179.15 s == JSON:2101 179.14683441700618; DAD_CIVIL_EVO_TOURNAMENT.md:8 356.85 s == dad_civil_evo_results.json:2533 356.849; FLORA deterministic_sha256 65486381758de8ac27611b96536b8e5ed8388c152d497da0b676e2c9f0ce4545 matches FLORA_MYCO_CAVE.md:8/:193 and flora_myco_results.json:2010.
  - No P0-class fabrication, holdout leakage, silent command bypass, or broken kernel replay found in any read line.

────────────────────────────────────────
FILES_INSPECTED (exact files and line ranges read)
────────────────────────────────────────

Directory: wc-opti/experiments/dec04_grand_convergence_s5/

Full reads:
  SHA256SUMS [1-26]
  README.md [1-25]
  BIO_LOCOMOTION_CAVE.md [1-120], [121-238] (=> 1-238)
  DAD_CIVIL_EVO_TOURNAMENT.md [1-222]
  FLORA_MYCO_CAVE.md [1-194]
  WILD_EVO_TOURNAMENT.md [1-254]
  JERK_ANISO_PROBE.md [1-187]
  bio_locomotion_ablations_results.json [1-200], [201-391] (=> 1-391)
  verify_grand_convergence_s5.py [1-220], [221-440] (=> 1-440)

Targeted slices:
  probe_wild_evo_tournament.py [110-160], [1920-1952]
  probe_bio_locomotion_opt.py [1095-1115], [1380-1403]
  probe_dad_civil_evo.py [1750-1773]
  probe_flora_myco.py [2000-2050]
  probe_jerk_aniso_opt.py [1-70], [1440-1450], [1845-1895]
  jerk_aniso_opt_results.json [1-55], [1837-1885], [1983-2022], [3630-3684]
  wild_evo_tournament_results.json [1-16], [1885-1900], [2065-2102]
  bio_locomotion_opt_results.json [1-60], [249-310]
  dad_civil_evo_results.json [1-18], [2515-2534]
  flora_myco_results.json [1-16], [2070-2087]

Read-only grep scans (line-numbered hits, whole directory; not full-file reads):
  "allow_nan"; "verify_bio_baseline_parity|--verify-bio-parity|--ablations-only|cal_seed"; "/home/|file://|scratch|$HOME|.venvs|.gemini|Documents|lean_check|/tmp/"; "0.0625|0.05|significan|p_min|p < 0.05|Wilcoxon"; "-0.0|+ 0.0|copysign|neg_zero|0.0 if|clean_|sanitize|_z(|norm_zero"; "NaN|Infinity|allow_nan|isnan|isfinite"; "significan|p < 0.05|Wilcoxon floor|p_min|2/2^5"; "-0.0\\b|: NaN|: Infinity" (*.json); "0.0 if obj == 0.0|_json_safe|normalize -0.0|copysign|convert non-finite"; "bio_baseline_parity_max_diff|pre_steelman|provenance|post_steelman|deterministic_sha256"; "exploratory|confirmatory|fresh_holdout|blind_holdout|fresh_holdout_all_terrain_summary"; "+ 0.0|0.0 +|normalize -0|_clean_float|def _f(|def _r(" (*.py); exact parity seed values; "10, 11, 12, 13, 14|fresh_seeds|test_seeds|dev_seeds"; "0.038736|0.015168|0.039593"; "p < 0.05|statistically significant|significant at|reject the null" (*.md); "INTERPOSE" (target=files); "cal_seed":|cal_seed = 0.

Not read in full (only the slices/scans above): probe_bio_locomotion_opt.py (1403L), probe_wild_evo_tournament.py (1952L), probe_dad_civil_evo.py (1773L), probe_flora_myco.py (2050L), probe_jerk_aniso_opt.py (1933L), bio_locomotion_opt_results.json (1320L), wild_evo_tournament_results.json (2102L), dad_civil_evo_results.json (2534L), flora_myco_results.json (2087L), jerk_aniso_opt_results.json (3684L). Findings are bounded strictly to the lines above.

session_id: local-bf7e7cfdf1e4982bcfa0458705302bc9914e5f3fbe109c251724d326d8ce305c


---

## T4 — `qwen / qwen4-max`
- **Log:** `QWEN_T4.log` (`sha256: 3fc016d2ac0d884d06e398bf3f6b9e67035667f525553822389a704509d94fa8`, `391073 B`) | **Prompt SHA-256:** `83edbfcb37f4b8e4...`

I have completed the T4 R2 audit with read-only tools. All mandate targets were cross-checked against code, JSON receipts, reports, and the manifest. Below is the structured report.

---

# TRACK T4 — R2 ADVERSARIAL VERIFICATION AUDIT

**Scope note / limitation:** Per execution constraints (single agent, read-only, no shell/write/web), I could **not** execute code. Therefore on-disk SHA-256 *byte-hash* recomputation, live 3× `-I` re-runs, and runtime parity were **not** performed by me. I verified: (a) report↔manifest digest **string** parity + file presence, (b) report↔JSON↔code **numeric/structural** consistency by reading, (c) seed-array **bit-parity** by direct comparison, (d) verifier **logic** by reading. The shipped `verify_grand_convergence_s5.py` performs the byte-hash/det_sha/parity checks when run; I confirmed its logic is genuine (non-tautological) and its R5 negative controls are real.

## VERDICT: NEEDS-FIX
## COUNTS: P0=0 | P1=3 | P2=7

---

## [P1] FINDINGS

### [P1] T4-P1-1 — FLORA F1 headline parameter count is stale (report 4,296 vs receipt/code 4,488)
- **Evidence:**
  - `FLORA_MYCO_CAVE.md:17` "Exact **`4,296` params (`0.00%`)**"; `:97` "exact `4,296` trainable params `0.00%` diff"; `:99` table header "Arm (`4,296` params exact)".
  - `flora_myco_results.json:232` `"matched_params": 4488`; every F1 arm `"n_params": 4488` (aux_loss, lossfree_uniform, myco_damped_logmarket, myco_raw_market, sinkhorn, std_topk).
  - `probe_flora_myco.py:651-652` `model = TopKMoE(d_in=24, d_hidden=16, d_out=8, n_experts=8, top_k=1)` → `_count_params`. Arithmetic: router `Linear(24,8)`=200 + 8×(w1 24·16=384 + b1 16 + w2 16·8=128 + b2 8 = 536) = 200+4288 = **4488**.
  - `verify_grand_convergence_s5.py:313-316` checks F1 macro/rare only — **no `matched_params` assertion**, so the mismatch passes verification.
- **Root cause:** md figure not updated to the shipped architecture; verifier has no param-count cross-check. The "0.00% diff" (inter-arm matching) is true, but the absolute count cited 3× is wrong by 192 (4.3%).
- **Remediation:** Correct `FLORA_MYCO_CAVE.md:17,97,99` to **4,488**. Add `_require(flora["arena_f1"]["matched_params"] == 4488)` + per-arm `n_params` equality to the verifier. (F3 `matched_params:3364` at `flora_myco_results.json:1415` correctly matches md "3,364" — defect isolated to F1.)

### [P1] T4-P1-2 — WILD Arena 1B `OpB` row asserts false "Exact parity" against the shipped steelman receipt
- **Evidence:**
  - `WILD_EVO_TOURNAMENT.md:110` "| PI `OpB_Purcell_Gauge` | `0.300` | `0.147572 ± 0.062736` | … | **Exact parity (`0.147572`)** |".
  - `bio_locomotion_opt_results.json:385-387` L2 `OpB_Purcell_Gauge` `test_mean = 0.016039702109319022`, `cal_best_cfg.lr = 0.01`. Grep for `0.14757` in bio JSON → **0 matches**.
  - `wild_evo_tournament_results.json` arena1b `PI_Purcell_Gauge` mean `0.14757176380142872`, `tuned_lr 0.3` (pre-steelman capture).
  - Contrast correctly-scoped siblings: `WILD md:99` (1A OpB) "Pre-steelman snapshot (`post-steelman: 0.032787`)"; `:93,94,108` similarly scoped. Header provenance `:9` discloses PI rows are pre-steelman.
- **Root cause:** The 1B OpB row uses "Exact parity" — the same phrase the table reserves for the bit-exact baselines (Nesterov/AdamW vs shipped bio JSON) — but 0.147572 ≠ shipped bio L2 OpB 0.016040 (different LR/config, pre-steelman). This is an overclaim directly in R1 P1-9's scope ("accurately scopes pre-steelman vs steelman PI rows without overclaiming").
- **Remediation:** Relabel `md:110` to "Pre-steelman snapshot (post-steelman `bio_locomotion`: `0.016040`, lr=0.01)" matching the 1A convention; reserve "Exact parity" for the three verified baselines.

### [P1] T4-P1-3 — WILD receipt/generator schema desync: pinned receipt lacks `bio_baseline_parity_max_diff` that the pinned generator emits
- **Evidence:**
  - `wild_evo_tournament_results.json` top-level keys (grep `^  "[a-z0-9_]+":`): `arena1`(:2), `arena2`(:532), `arena3`(:724), `arena4a_murray`(:1312), `arena4b_cataglyphis`(:1634), `bonus_w6`(:1897), `cpu_only`(:2092), `schema`(:2093), `seeds`(:2094), `total_wall_sec`(:2101). Grep `parity|bio_baseline` → **0 matches**.
  - `probe_wild_evo_tournament.py:1930-1942` `main()` payload **unconditionally** includes `"bio_baseline_parity_max_diff": baseline_parity` (`:1935`); `baseline_parity = verify_bio_baseline_parity(a1, bio_json) if bio_json.is_file() else {}` (`:1929`). Even `{}` would serialize the key.
  - `WILD_EVO_TOURNAMENT.md:7-8` attributes the receipt to script `sha256 627594fe…` (= `SHA256SUMS:23`).
  - `verify_grand_convergence_s5.py:271-283` enforces parity from seed arrays but **never asserts the receipt contains the parity field** → desync undetected.
- **Root cause:** The shipped receipt was produced by an earlier script/bio state (pre-steelman PI rows, before the parity-field addition) and was not regenerated after the R1 P1-9 remediation. The pinned generator (627594fe) does **not** reproduce the pinned receipt's schema. (Underlying parity data is correct — see CLEAN_VERIFIED — so this is a provenance/reproducibility break, not fabrication.)
- **Remediation:** Regenerate `wild_evo_tournament_results.json` with the current script (embeds parity field; PI rows become steelman → update md tables/provenance), refresh `SHA256SUMS` + md digests; **or** pin the receipt to its actual historical generator SHA and document it. Add `_require("bio_baseline_parity_max_diff" in wild)` to the verifier.

---

## [P2] FINDINGS

### [P2] T4-P2-1 — FLORA "+9.16%" inflation uses the wrong percentage base
- `FLORA_MYCO_CAVE.md:42` (F2b) "naive linear rescaling … **strictly hurts** zero-shot MSE (`+9.16%`, `5/5`)"; `:51` (LR-04) "inflates zero-shot MSE by **`+9.16%` (`5/5`)**".
- `flora_myco_results.json` F2 comparison `g09_pin1_vs_pin1_naive_rescale.random_25_zs.rel_pct = -9.16` (rescued **vs** naive). Naive-vs-rescued = 2.18204/1.98215−1 = **+10.08%**, not +9.16%. `md:138` correctly states "−9.16%".
- **Fix:** phrase as "naive inflates MSE +10.08% vs MMSE-safe" or "MMSE-safe cuts naive −9.16%".

### [P2] T4-P2-2 — WILD "exact √T diffusion / Cramér-Rao floor" overclaim
- `WILD_EVO_TOURNAMENT.md:31` "matching the **exact** $\sqrt{T}$ diffusive Cramér-Rao floor"; `:205` "error grows as **exact** sensor-noise diffusion $\propto\sqrt{T}$ (`3.22 → 7.12 → 10.13 → 16.95`)".
- `wild_evo_tournament_results.json` W5 means: T128 3.21991, T500 7.11568, T1000 10.12536, T2000 16.95407. 16.954/3.220 = 5.265 vs √(2000/128)=3.953 → fitted exponent ≈ **0.60**, not 0.50.
- **Fix:** soften to "approximately diffusive (super-√T, exponent ≈0.6)" or report the fit. The verified 12.6–13.1× / 10.3–10.4× win claims are unaffected.

### [P2] T4-P2-3 — Jerk dev-split labeling inconsistent with md reclassification
- `probe_jerk_aniso_opt.py:1927` prints "**PRIMARY PARITY SPLIT: SEEDS 0..4**" (no EXPLORATORY/DEV marker); `jerk_aniso_opt_results.json:3646+` dev `kill_gates` store raw `"PASS"`/`"PARTIAL"` without a non-confirmatory scope field.
- `JERK_ANISO_PROBE.md:6,15,24,28` correctly reclassifies 0..4 as EXPLORATORY/DEV and restricts confirmatory PASS to blind 10..14 (R1 P1-10 closed in md).
- **Fix:** add split-scope metadata to the JSON (e.g. `"split_scope": {"benchmarks":"EXPLORATORY_DEV","fresh_holdout_*":"CONFIRMATORY_BLIND"}`) and align the py print tag/docstring with the md.

### [P2] T4-P2-4 — `-0.0→0.0` normalization absent in jerk/dad/flora/wild writers
- `probe_jerk_aniso_opt.py:1441-1448` `_json_safe` maps non-finite→None but **lacks** the `0.0 if obj==0.0 else obj` line that `probe_bio_locomotion_opt.py:1102-1112` has.
- `probe_dad_civil_evo.py:1757-1768` dumps payload directly (only targeted lambda at `:525`); `probe_flora_myco.py:2008-2029` and `probe_wild_evo_tournament.py:1930-1944` have no global normalizer.
- Shipped JSONs are clean (grep `-0\.0+\b` across `*.json` → **0 matches**) and the verifier rejects −0.0 fail-closed (`verify:64-84`), but `allow_nan=False` does **not** catch −0.0, so a future run could emit a receipt the verifier rejects.
- **Fix:** unify `_json_safe` (finite→None **and** −0.0→0.0) across all probes.

### [P2] T4-P2-5 — Verifier hardcodes parity max-diff + narrow JSON hygiene + coverage gaps
- `verify_grand_convergence_s5.py:347` `"wild_bio_baseline_parity_max_diff": 0.0` is a **literal**, not the computed max (actual diffs are 0.0, so factually correct for shipped data, but not derived).
- `verify:139-142` JSON hygiene checks only `/home/` + CRLF, whereas md/py check all 7 needles (`:94-100,118-130`) — a JSON containing `file://`/scratch/venv/tmp would pass.
- No `flora matched_params` assertion (enables T4-P1-1); no jerk blind kill-gate enforcement (Gate2 acc≥0.9885 / Gate3 PASS present in JSON at `:1983-2016` but unasserted).
- **Fix:** report `max(computed diffs)`; extend JSON hygiene needles; add flora-param and jerk-blind-gate assertions.

### [P2] T4-P2-6 — BIO LR-grid span overstated ("5-decade" / "5+ orders for ALL")
- `probe_bio_locomotion_opt.py:1068` docstring "Dense symmetric LR grids across **5+ orders of magnitude for ALL optimizers**"; `:1069-1070` `sgd_lrs` 1e-5..3e-1 = **4.48** decades, `norm_lrs` 3e-4..1.0 = **3.52** decades. `BIO_LOCOMOTION_CAVE.md:91` "symmetric **5-decade** grid".
- **Fix:** correct to "≈3.5–4.5 decades, half-decade-spaced symmetric grid".

### [P2] T4-P2-7 — WILD full-run parity is fail-open
- `probe_wild_evo_tournament.py:1929` `… if bio_json.is_file() else {}` silently skips parity when the bio receipt is missing. The standalone verifier is unconditional (`verify:271-283`), so risk is low.
- **Fix:** `_require(bio_json.is_file(), …)` in the probe's full run (fail-closed).

---

## R1_CLOSURE_CHECK

| R1 item | Status | Evidence |
|---|---|---|
| **P1-8** SHA-256 & path parity | **CLOSED** | 26/26 manifest files present (glob); every script/JSON digest cited in the 5 kingdom reports + README matches `SHA256SUMS` strings exactly (BIO md:7-9→manifest:17,11,10; DAD md:7-8→18,12; FLORA md:7-8,193→19,13; WILD md:7-8→23,26; JERK md:8-9→21,16; README:6 gc det prefix `61efdcb6b2a0c811` = verify:194 pin). *Caveat: byte-hash recomputation requires execution (verify:148-167); read-only audit verified string parity + presence.* Non-shipped historical prefixes (`750de18c`, `34ac39c7`, `6cfc758c`, INTERPOSE/portal digests) are not manifest entries → no parity obligation. |
| **P1-9** Bio ablations + live wild-vs-bio parity | **PARTIAL** | Ablations **CLOSED** (code+JSON+md 1:1, det_sha, cal/test seeds). Live parity CLI (`wild py:114-141,1950-1951`) + verifier (`:271-283`) **CLOSED**; baselines bit-exact. **Residual:** T4-P1-2 (OpB mislabel) + T4-P1-3 (receipt desync). |
| **P1-10** Jerk 0..4 non-blind reclassification | **CLOSED** | `JERK md:6,15,24,28` explicit EXPLORATORY/DEV; confirmatory PASS strictly blind 10..14; verifier enforces blind-only (`:295-298`). Residual labeling P2-3. |
| **P1-11** n=5 Wilcoxon p_min phrasing | **CLOSED** | All 5 reports + README use exact p≥0.0625 with floor disclosures (`JERK:15`, `README:16`); `dad py:70-95` exact enumeration (2/2^5 floor); grep found **no** `p<0.05` significance claim. |
| **P2-6** hygiene (host/file:///scratch) | **CLOSED** | Grep across all `.md/.py/.json`: only `verify:98` split-string needle; zero absolute host paths. Relative `scratch/INTERPOSE_*.json` refs are non-host provenance mentions. |
| **P2-14** allow_nan=False | **CLOSED** | `bio:1287,1391,1394`; `wild:1944`; `dad:1768`; `flora:2022,2029`; `jerk:1881`; verifier throughout. |
| **P2-15** −0.0 in dad JSON | **CLOSED** | `dad py:525` lambda → `dad JSON` Z1 `gain_vs_Z_dB: 0.0`; grep `-0.0` across all JSON → 0 matches. |
| **P2-18** (doc/numeric hardening cluster) | **PARTIAL** | No regression; residual minor hardening logged as T4-P2-1..7. *(Scope inferred from mandate grouping.)* |

---

## CLEAN_VERIFIED (end-to-end, zero defects)

- **Bio ablations 1:1** (`bio_locomotion_ablations_results.json` full 1-392 ↔ `BIO md:176-186`): all 24 mean/median cells, L3B val_acc (Full 91.15%, NormMom 78.54%, Tail 67.08%, Morph 59.06%, Strouhal 96.67%, Riblet 62.29%), `det_sha256 5555f50bd43b018b…`, `cal_seeds[100,101]`, `test_seeds[0..4]`. Code `run_component_ablations` (`bio py:1322-1394`): flags `enable_tail/morph/strouhal`, `riblet_perp_scale=0.6`, cal-only LR selection, `_json_safe` (−0.0+non-finite), `allow_nan=False`, det_sha scheme matches verifier `:262-269`. Synergy ratios 4.6×–258× (L1) / 1.3×–2.6× (L3A) recomputed ✓.
- **Bio main receipt** (`bio_locomotion_opt_results.json` full 1-1321 ↔ BIO md): all 5 landscapes × 8 optimizers, verdicts, 5 exact invariants (T1a 0.0, T1b 2.258e-15, T1c rel_err 4.86e-7, T2 excess −1.61e-8, T3 drift 6.5124, T4 1.776e-15, T5 OpC 1.66e-16 / AdamW 1.1729). L1 OpC `3.674919e-05` **bit-identical** to ablations Full_OpC. 176×/1054×/9.3×/236×/3189× ratios recomputed ✓.
- **Wild↔bio baseline parity (load-bearing):** L1_Nesterov, L2_Nesterov, L2_AdamW_wd0 `final_clean_seeds` **bit-identical** to bio `test_scores` (max diff **0.0**). `verify_bio_baseline_parity` (`wild py:114-134`) genuinely reads bio JSON, len==5, ≤1e-12; verifier independently enforces (`:271-283`) + R5-5 drift control (`:385-388`). `run_arena1` (`wild py:504-619`) imports current bio module; baselines invariant under steelman revision.
- **Jerk** (`jerk_aniso_opt_results.json` dev 1-450 + blind 1837-2202,3235-3684 ↔ JERK md): dev+blind all_terrain_summary (Coupled blind gmean 1.1681, rank 1.8, top2 4/5, 23/25; dev 1.5327/2.4/3/24-25), kill_gates (blind Gate2 JSAF acc 0.98854, Gate3 PASS; dev Gate3 1.5327), A2 blind (W1 113.895, AdamW 264.84, yield/integrity extras), L1 blind, L3B val_acc (JSAF 0.98854, Coupled 0.98542). Shared arms (Nesterov/AdamW/OpC/OpA/NormMom/W1) **bit-identical** to bio/wild dev. Harness `evaluate_firm_landscape`/`evaluate_a2_yielding` (`jerk py:1501-1690`): cal (100,101)/99 locked, blind 10..14 reuses cal config — **no peeking/re-calibration**.
- **Dad** (`dad_civil_evo_results.json` 1-450,879-1013,2085-2535 ↔ DAD md): C1 (79,888 params, FLOPs 78784/77568/78912, all per-seed/mean cells, p=0.0625, wins), C3 (roundtrip 3.55e-15, E8+H64 2bpw 0.10015, win counts 5/5, p=0.0625), C4 (PreNorm C² 0.2646/per-seed, plain_16L, FALSIFIED), C5 (FULL 0.043288, baseline 0.211034, −79.5%/4.87×, fusion wins all 5, p=0.0625), part0 T1-T4 (λ2 1.6522, conductance, Lyapunov traj, Voronoi G/dB, ant-mill erank 0.0861/0.0862). `_exact_wilcoxon_two_sided_5` (`dad py:70-95`) correct exact enumeration.
- **Flora** (`flora_myco_results.json` 1-900,1638-2088 ↔ FLORA md): F1 all MSE/NMI/entropy/alive/per-seed + comparisons (p≥0.0625), F2 (sparsity 69.92%, MACs 6768/6720, g09/g15/Dense/Magnitude/Random cells, γ-transition, MMSE rescue −9.16%/−4.46%), F3 (Soft 2.4804/0.00034/98.05%, GradClip 2.36515/0.01158, −97.04%/34×, all per-seed), part0 T1-T4, `det_sha 65486381…` scheme matches verifier `:182-192`. F3 params 3364 ✓.
- **Wild arenas** (`wild JSON` 1-450,532-724,1312-2103 ↔ WILD md): arena1a/1b/1c (all means/medians/win-rates/latches), arena2 (W1 116.074±33.636 5/5 sweep, Nesterov yield 90.95%, 2.44×/3.97×/4.75×/14.0×), arena4a Murray (Uniform 0.14998/0.15765, W4 0.18084/0.19064, +20.57%/+20.93%, param/MAC ≤0.79%), arena4b W5 (10.125/16.954, 12.6–13.1×/10.3–10.4×, params 2377/2387 +0.42%), bonus W6a/W6b (all reduction %, flips, fold singularity 2.15e5).
- **Verifier robustness** (`verify_grand_convergence_s5.py` full 1-441): 9 REQUIRED_JSONS incl. all 5 bio/evo/aniso + ablations; strict RFC-8259 (NaN/Inf/−0.0 reject `:64-84`); on-disk SHA256SUMS hash check (`:148-167`); det_sha recompute gc/l2b/bio_ab/flora (`:170-192`); zero-peeking l2b selection recomputed (`:215-225`); R5 6 genuine negative controls (`:365-410`); split-string hygiene needles; canonical payload sha256 output.
- **Hygiene / allow_nan / −0.0 / Wilcoxon** across all track files (greps): zero absolute host/file:///scratch paths; `allow_nan=False` in all writers; zero −0.0 literals in any JSON; all p≥0.0625, no significance overclaim.

---

## FILES_INSPECTED (exact ranges read)

- `SHA256SUMS` [1-27]; `README.md` [1-26]
- `verify_grand_convergence_s5.py` [1-188, 189-363, 364-441] (full)
- `JERK_ANISO_PROBE.md` [1-143, 144-188] (full); `BIO_LOCOMOTION_CAVE.md` [1-93, 94-163, 164-239] (full); `DAD_CIVIL_EVO_TOURNAMENT.md` [1-115, 116-175, 176-223] (full); `FLORA_MYCO_CAVE.md` [1-90, 91-150, 151-195] (full); `WILD_EVO_TOURNAMENT.md` [1-60, 61-120, 121-185, 186-255] (full)
- `bio_locomotion_ablations_results.json` [1-392] (full); `bio_locomotion_opt_results.json` [1-450, 451-900, 901-1321] (full)
- `probe_bio_locomotion_opt.py` [1-450, 451-900, 901-1100, 1100-1404] (full)
- `probe_wild_evo_tournament.py` [1-450, 451-625, 1880-1953] + targeted greps (114-141, 1928-1951); *626-1879 not line-read (arena2-4b impl covered via JSON↔md cross-check)*
- `probe_dad_civil_evo.py` [51-130, 1700-1774] + greps (445,504,525,1074-1093,1768); *131-1699 not line-read*
- `probe_flora_myco.py` [600-689, 1990-2051] + greps (652,778,845-913,1601,1804,1886-1990,2022-2029); *1-599,690-1989 not line-read*
- `probe_jerk_aniso_opt.py` [1-450, 1431-1490, 1491-1700, 1800-1934] + greps (1505,1591,1674,1874-1928); *451-1430 not line-read (JSAF/Coupled impl)*
- `wild_evo_tournament_results.json` [1-450, 532-724, 1312-1634, 1653-2103] + top-level-key grep; *451-531, 725-1311 (arena3) not line-read*
- `dad_civil_evo_results.json` [1-450, 879-1013, 2085-2535] + verdict/roundtrip greps; *451-878 (C2), 1014-2084 (C3 tail/C4 head) not line-read*
- `flora_myco_results.json` [1-450, 451-900, 1638-2088] + matched_params grep; *901-1637 (F2 tail/F3 head) not line-read*
- `jerk_aniso_opt_results.json` [1-450, 1837-2018, 2018-2202, 3235-3684] + section/val_acc greps; *451-1836 (dev L2/L3A/L3B/A2), 2203-3234 (blind L2/L3A/L3B) not line-read*
- Directory-wide read-only greps: host/file:///scratch needles; `allow_nan|copysign|neg_zero|normalize`; `-0\.0+\b` (JSON); Wilcoxon `p` phrasing (md); `sha256:` citations (md); `scratch/|expedition|INTERPOSE`.

**Coverage caveat:** unread implementation slices were not asserted upon; findings cite only lines actually read or grep-confirmed. The three P1s are fully evidenced. No P0 (fabrication, holdout leakage, silent bypass, broken replay) was found — blind 10..14 is properly cal-locked and separated, the verifier's parity/selection/det_sha checks are genuine with real negative controls, and all shipped numeric claims I cross-checked match their receipts except the three P1 items above.

