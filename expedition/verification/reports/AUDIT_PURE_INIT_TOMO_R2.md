# Blinded External Audit Report (R2): `EXP-PURE-INIT-AXIOM-TOMOGRAPHY`

- **Audit Round:** R2 (Independent Cross-Architecture Blinded Verification)
- **Target Study:** `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/`
- **Date (UTC):** `2026-12-03`
- **Verdict:** **`PASS` (`P0 = 0 | P1 = 0 | P2 = 6`)**
- **Study Artifacts Audited (Unmodified):**
  - `STUDY_REPORT.md`: `sha256:8dfe20b6f8ffe400ae3036e4476a2b7c58cc1cefbbea59c0c9c867043e17058d`
  - `STAGE1_VERDICT.json`: `sha256:0f78417a1a2f6970101f1e53f1b5ea4d2bc5c44d1472ecc7bf4d1a4118955712`

---

## 1. External Reviewer Provenance & Snapshot Isolation

- **External CLI / Model:** `qwen` CLI running **`qwen4-max`** (cross-architecture vs R1's `hermes` `tencent/hy4`; `$0` cloud credits, zero Claude)
- **Wrapper Invocation:** `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --prompt .../r2_prompt.md --log .../r2_qwen.log --cwd .../r2 --timeout 1200`
  - Underlying CLI flags: `qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s ... -o stream-json -p <prompt>`
- **External Run Outcome:** `rc = 0`, `elapsed = 454.6s` (`duration_ms = 453825`, `19` turns, `2,166,729` input / `44,552` output tokens, `session_id: 8284c0c1-f007-4cad-a1ab-6520d004786d`, `7,693 B` critique), external verdict **`P0=0 P1=0 P2=6`** (`VERDICT: PASS`)
- **Blindness Check:** Prompt verified clean (`BLINDNESS_GREP_CLEAN=1`; zero model/vendor/tier/CLI names or internal workflow IDs)
- **Snapshot Isolation & Cleanup:** Executed over isolated read-only snapshot `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit/r2/` (`PYTHONDONTWRITEBYTECODE=1`, `.lake/`, `__pycache__/`, and `*.pyc` excluded, `chmod -R a-w`). Post-run parity verified (`POST_RUN_SNAP_PARITY_RC=0` via `diff -rq`), raw critique archived to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PURE_INIT_TOMO_R2.md` (`sha256:06c051d410ce6648855eefeb48b3f7a57c601ad6e6e7ca87d4a4401953e5b5c2`, `audit-check --safety-scan --include-host-hygiene` = `0` findings), and snapshot + parent directory deleted (**`SNAP_GONE=1`**, `PYCACHE=0`).

---

## 2. Independent Deterministic Verification Results

All deterministic gates were re-executed independently against `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, isolated temporary Lake directory for Lean compilation):

| Deterministic Check | Command / Scope | Observed Result |
|---|---|---|
| **Lean 4.36.0 Toolchain** | `lean --version` | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| **Isolated `lake build` & Warnings** | `lake build` + `lake env lean -DwarningAsError=true PureInitTomo.lean` | `lake_build: rc=0`, `warn_err: rc=0` |
| **All-Theorem `#print axioms`** | `lake env lean VerifyAxioms.lean` | `vax: rc=0`, **`91/91`** `PureInitTomo.*` verified (`28` `[]`, `32` `[propext]`, `0` `[Quot.sound]`, `31` `[propext, Quot.sound]`, `0` forbidden) |
| **Kernel Checker (`--fresh`)** | `lake env leanchecker --fresh PureInitTomo` & `VerifyAxioms` | `lc_spec: rc=0`, `lc_vax: rc=0` |
| **`3x -I` Test Suite Parity** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `tests/test_pure_init_tomo.py` | `RC=0` across all 3 modes (`13/13` tests `OK`, `0` bare `assert`s, `3x_TESTS_STDOUT_IDENTICAL=1`) |
| **`3x -I` Verifier Parity** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `src/verify_study.py --check` | `RC=0` across all 3 modes (`CHECK_OK mode=static live_lean_executed=False on_disk_mode=live_lean on_disk_overall_pass=True`, `3x_VERIFY_IDENTICAL=1`) |
| **Live-Lean Verifier Parity** | `python3 -I -B src/verify_study.py --live-lean --check` | `RC=0` (`CHECK_OK mode=live live_lean_executed=True overall_pass=True`) |
| **Mutation Testing (`aletheia mutate`)** | `python3 -B -m aletheia mutate src/verify_study.py --work-root . --test-cmd "python3 -I -B tests/test_pure_init_tomo.py" --max-mutants 0 --workers 4 --json` | **`255 / 255` (`100.0%`)** killed, `0` survivors, `truncated=false`, `null_mutant=passed` |
| **Hygiene & Static Lean Audit** | `aletheia audit-check . --safety-scan --lean-audit --allow-project-import PureInitTomo --json` | `PASS` (`0` findings across `20` files: `6` `.py`, `7` `.json`, `2` `.lean`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety findings) |
| **Artifact SHA-256 Anchors (`19/19`)** | All `19` non-self digests in `STAGE1_VERDICT.json:92-112` across `20` disk files | `19/19` exact byte match (`missing_in_anchor=[]`, `sha_mismatches=[]`) |
| **Raw JSON Cross-Derivation** | `data/*.json` vs `STAGE1_VERDICT.json` & `STUDY_REPORT.md` | Arm A `180` probes / `18` families (`125` clean: `48 []`, `18 [propext]`, `58 [propext, Quot.sound]`, `1 [Quot.sound]`; `48 [propext, Classical.choice, Quot.sound]` + `1 [Classical.choice]`; `5` `native_decide`; `1` `sorryAx`; `8` `init_choice_contagion_roots` incl. `Int.instLinearOrderPackage` & `init_beq_int_type_rfl`); Held-out 60 (`57` constructive / `3` NC, `56/57` rescued, `0/3` NC, `19 []`, `56/56 leanchecker_rc=0`); `wc-spec` (`120` eval sigs `0/0/0`, `5` rounds / `17` histograms `0` choice-only, `15/15` Stage-4 rescued across `13` unique tasks / `15` unique pairs, `15/15 leanchecker_rc=0`); P395 MIT (`15` lemmas: `3` baseline + `12/12` rescued, `6 []`, `15/15 leanchecker_rc=0`, LICENSE SHA `8d3e798f...` & source SHA `f241d483...` verified); `lean_formalization_axioms.json` (`91` thms: `28/32/0/31`) |
| **Live Spot-Checks & Edge Guards** | Live `#print axioms` on `Int.instLinearOrderPackage` & `(x == x)` `Int`; live `rescue_pure_init_proof` on `su2_two_axis_det_zero`; guard probes (`parse_finite_float`, `strict_json_eq`, `verify_statement_preserved`, lexer) | `Int.instLinearOrderPackage` & `beq_int_rfl` both `[propext, Classical.choice, Quot.sound]`; `su2_two_axis_det_zero` rescued live (`T3c_prefix_int_ring_norm`, `['propext', 'Quot.sound']`, `statement_preserved=True`, `leanchecker_rc=0`); `1e-999` -> `GuardError [JSON_UNDERFLOW_FLOAT]`, `-0.0` -> `GuardError [JSON_NEG_ZERO_FLOAT]`, `strict_json_eq(-0.0, 0.0)=False`, `strict_json_eq(True, 1)=False`, `let`/`have :=` & multi-decl tampers rejected (`False`), `s!"{sorry}"` -> `['sorry']`, `hr"x"` -> `'hr   '` |

---

## 3. R1 Remediation Closure Audit (`10/10 P1` + `7/7 P2` Verified Closed)

- **`R1 P1-1` (MIT provenance & snapshot):** Closed. `data/p395_mit_LICENSE.txt` and `data/p395_mit_source_snapshot.txt` are shipped, SHA-verified offline in `validate_mit_audit` (`src/verify_study.py:578-611`), and hardcoded `license_verified_live_gh_api` is explicitly rejected (`MIT_FORBIDDEN_HARDCODED_GH_FLAG`).
- **`R1 P1-2` (`Int.instLinearOrderPackage` data backing):** Closed. Recorded in `data/axiom_tomography_matrix.json` `init_choice_contagion_roots` (`8` roots including `Int.instLinearOrderPackage` and `init_beq_int_type_rfl`) and live-verified.
- **`R1 P1-3` (`--check` static mode & `overall_pass == all(kill_gates)`):** Closed. Static `--check` validates all verdict sections, distinguishes `live_lean_executed=False` / `static_lean_only` (`KG4=False`, `overall_pass=False`) from `live_lean` (`KG4=True`, `overall_pass=True`), and rejects `overall_pass` drift (`src/verify_study.py:1069-1141`).
- **`R1 P1-4` (`parse_finite_float` underflow/`-0.0` & JSON error wrapping):** Closed (`src/lean_kernel_utils.py:111-149`, verified live).
- **`R1 P1-5` (`validate_wcspec_benchmark` & 120 eval sigs):** Closed. Programmatically implemented (`src/run_rewriter_benchmarks.py:308` `_scan_wcspec_eval_signatures`), exact counts (`5` rounds, `17` histograms, `120` signatures, `3,788` verdicts, `0` choice-only), `leanchecker_rc == 0` enforced, `(task_id, original_proof)` uniqueness enforced.
- **`R1 P1-6` (`validate_mit_audit`):** Closed (`len(lemmas) == 15`, `leanchecker_rc == 0`, full summary & snapshot cross-checks, `0` fail-open defaults).
- **`R1 P1-7` (`validate_tomography_matrix` & `validate_heldout_benchmark`):** Closed (exact `180/18/10` and `60/57/56/3` counts and full raw-row axiom/status/fresh cross-checks).
- **`R1 P1-8` (`arm_c_lean_live` 4-bucket & static snapshot):** Closed (`_classify_pure_init_bucket` separates `[Quot.sound]` from `[propext, Quot.sound]`; `data/lean_formalization_axioms.json` captures all `91` theorems).
- **`R1 P1-9` (Section 2 scope disclosure):** Closed (`STUDY_REPORT.md:80` and `lean/PureInitTomo.lean:10,268-269` explicitly scope Section 2 to abstract rank algebra & `Eq` transport).
- **`R1 P1-10` (Depth-0 `let`/`have :=` & multi-decl smuggling):** Closed (`src/lean_kernel_utils.py:458-551`, verified live and enabling `15/15` MIT rescue on `su2_two_axis_det_zero`).
- **`R1 P2-1`..`P2-7`:** Closed (`STUDY_REPORT.md:14-15` exact 4-bucket tomography histogram, `PureInitTomo.lean` `91`-theorem total updated [see `R2 P2-1` for Sec 2/3 split], `s!"{...}"` + `hr"` lexer, `Classical.*`/`native_decide` static tokens & computed `statement_preserved`, `13/13` tests incl. live `parse_print_axioms`, `19/19` non-self SHAs + secret scan, Stage-4 `(task_id, original_proof)` uniqueness & `Gemma-4-31B` wording).

---

## 4. Verified R2 Findings (`P0 = 0 | P1 = 0 | P2 = 6`)

Zero `P0` and zero `P1` defects were found. Six minor non-blocking `P2` documentation/hardening items were independently confirmed:

1. **`P2-1` — Section 2/3 Theorem Sub-Counts Misstated (`lean/PureInitTomo.lean:9,11,267,482`, `STUDY_REPORT.md:80-81`):**
   - Comments and report state Section 2 has `27` theorems and Section 3 has `34` theorems; actual `theorem` declarations in `PureInitTomo.lean` are **`30` (Section 1)**, **`25` (Section 2, lines `339-473`)**, and **`36` (Section 3, lines `488-706`)**. Total `91` theorems is exact and all `91/91` are verified in `VerifyAxioms.lean`. Narrative split only; zero verification impact.
2. **`P2-2` — Stage-4 Cure Variant Name Mismatch (`STUDY_REPORT.md:68`, `data/wcspec_live_rescue.json`):**
   - `STUDY_REPORT.md:68` writes `"cured by T1b repeat' constructor; all_goals omega"`, whereas all `15/15` Stage-4 records in `data/wcspec_live_rescue.json` record `winning_rule_id: "T1b_single_ctor_to_repeat_first"` with rewritten tactic `(repeat' first | constructor | omega)`. The rescues and `leanchecker_rc = 0` certifications are authentic.
3. **`P2-3` — `normalize_statement_header` Collapses String-Literal Whitespace (`src/lean_kernel_utils.py:538-541`):**
   - `normalize_statement_header` invokes `strip_lean_comments_and_strings(header, keep_strings=True)` followed by `re.sub(r"\s+", " ", cleaned).strip()`, which collapses consecutive whitespace inside string literals if a theorem type contains one. No shipped probe, formal theorem, or benchmark lemma contains string literals in its theorem type; latent edge case only.
4. **`P2-4` — `axioms_observed` Flag Not Enforced by `rescue_pure_init_proof` (`src/lean_kernel_utils.py:705-712`, `src/pure_init_rewriter.py:526,594`):**
   - `run_isolated_lean_probe` sets `"axioms": axioms if axioms is not None else []` and records `"axioms_observed": axioms is not None` alongside `"pure_init_clean": is_pure_init_clean(lean_rc, axioms)` (which uses raw `axioms` where `None -> False`). However, `rescue_pure_init_proof` (`:526` and `:594`) checks `is_pure_init_clean(res["lean_rc"], res["axioms"])` without checking `res["axioms_observed"]` (or `res["pure_init_clean"]`). On Lean `4.36.0` single-theorem inputs, `#print axioms <thm_name>` fails compilation unless the theorem exists and emits its axiom line, and `leanchecker` independently verifies the `.olean`; checking `res["axioms_observed"] and res["pure_init_clean"]` is recommended defense-in-depth.
5. **`P2-5` — Static `Classical.*` Scan Requires Adjacent Dot (`src/lean_kernel_utils.py:49`):**
   - `_CLASSICAL_PREFIX_RE` (`r"(?<![A-Za-z0-9_'])Classical\."`) does not match spaced qualified names such as `Classical . choice`. Live `#print axioms` and `leanchecker` gates still catch any resulting `Classical.choice` dependency.
6. **`P2-6` — Minor `validate_tomography_matrix` Tamper-Hardening (`src/verify_study.py:165-357`):**
   - `validate_tomography_matrix` does not value-check top-level `lean_version` or `allowed_axioms` against `4.36.0` / `["propext", "Quot.sound"]`, and validates `init_choice_contagion_roots` by required key membership (`6` choice roots + `2` clean roots) without pinning `len(roots) == 8` or exact per-root axiom arrays. All shipped JSON values match `STUDY_REPORT.md` and live Lean `4.36.0`.

---

## 5. Final Sign-Off

**VERDICT: `PASS`** (`P0 = 0 | P1 = 0 | P2 = 6`). All `10/10` R1 `P1` blockers and `7/7` R1 `P2` items are closed; live Lean `4.36.0` (`91/91` theorems, `leanchecker --fresh RC=0`), `3x -I` bit-identical parity (`13/13` tests, `--check`), `--live-lean --check`, `255/255` (`100.0%`) mutation kill rate, `audit-check` (`0` findings), and raw-data cross-derivations all pass cleanly.
